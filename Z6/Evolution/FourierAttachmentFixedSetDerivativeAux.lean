module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

import PercLib.Percolation.Bond.SpatialMoments.Derivative
import PercLib.Percolation.Bond.ClusterCorrelation.RevealedCluster
import PercLib.Percolation.Bond.LocalConvergence
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import PercLib.Probability.Coupling.Monotone

/-!
# Finite-volume differentiation of a marked cluster
Conditioning on the revealed cluster identifies the oriented merger gain.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary78.Domain

abbrev Site := Fin 6 → ℤ

section FiniteVolume

open PercLib.Percolation.Bond hiding cluster
private abbrev percCluster := @PercLib.Percolation.Bond.cluster

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
open Classical in
private theorem finite_reveal (q : Sym2 V → unitInterval)
    (o a y : V) (g : V → ℝ) :
    (∫ ω, (if a ∈ percCluster ω o ∧ y ∉ percCluster ω o then ∑ z, (percCluster ω y).indicator g z else 0)
      ∂law q) =
      ∫ ω, (if a ∈ percCluster ω o then ∑ z, (law q).real (localConn (percCluster ω o)ᶜ y z) * g z
        else 0) ∂law q := by
  classical
  let f (ω : Config V) := if a ∈ percCluster ω o ∧ y ∉ percCluster ω o then ∑ z, (percCluster ω y).indicator g z else 0
  change (∫ ω, f ω ∂law q) = _
  have hf : Measurable f := Measurable.of_discrete
  calc
    _ = ∫ p, f (restoreMap o p) ∂(law q).prod (law q) := by
      conv_lhs => rw [← map_restoreMap q o]
      rw [integral_map (measurable_restoreMap o).aemeasurable hf.aestronglyMeasurable]
    _ = ∫ ω, ∫ η, f (restoreMap o (ω, η)) ∂law q ∂law q := integral_prod _ (Integrable.of_finite)
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      by_cases ha : a ∈ percCluster ω o
      · by_cases hy : y ∈ percCluster ω o
        · simp [f, cluster_restoreMap, ha, hy, localConn_of_notMem (show y ∉ (percCluster ω o)ᶜ from fun h => h hy)]
        · have he (η : Config V) : f (restoreMap o (ω, η)) =
              ∑ z, (localConn (percCluster ω o)ᶜ y z).indicator (fun _ => g z) η := by
            simp only [f, cluster_restoreMap, ha, hy, not_false_eq_true, and_self, ite_true]
            apply Finset.sum_congr rfl
            intro z _
            have h : z ∈ percCluster (restoreMap o (ω, η)) y ↔ η ∈ localConn (percCluster ω o)ᶜ y z :=
              restoreMap_mem_conn_iff_of_notMem hy z
            simp only [Set.indicator_apply, h]
          simp_rw [he]
          rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), ite_eq_left ha]
          apply Finset.sum_congr rfl
          intro z _
          rw [integral_indicator (measurableSet_localConn ..), setIntegral_const, smul_eq_mul]
      · simp [f, ha, cluster_restoreMap]

open Classical in
private theorem finite_deriv (J : Sym2 V → ℝ≥0) (o : V) (g : V → ℝ)
    {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => ∫ ω, ∑ z, (percCluster ω o).indicator g z ∂law (intensityProfile J t.toNNReal))
      (∫ ω, ∑ a, ∑ y, (J s(a,y) : ℝ) *
        (if a ∈ percCluster ω o then
          ∑ z, (law (intensityProfile J b.toNNReal)).real (localConn (percCluster ω o)ᶜ y z) * g z else 0)
        ∂law (intensityProfile J b.toNNReal)) b := by
  classical
  let lam := fun (t : ℝ) (e : Sym2 V) => t.toNNReal * J e
  have hlam (e) : HasDerivAt (fun t => (lam t e : ℝ)) (J e : ℝ) b := by
    apply ((hasDerivAt_id b).mul_const (J e : ℝ) |>.congr_deriv (one_mul _)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hb] with t ht
    simp [lam, Real.coe_toNNReal _ ht.le]
  have he (t : ℝ) : intensityProfile (lam t) 1 = intensityProfile J t.toNNReal := by
    funext e
    apply Subtype.ext
    simp [intensityProfile, lam]
  have h := hasDerivAt_integral_sum_cluster lam (fun e => (J e : ℝ)) b hlam o g
  simp_rw [he] at h
  apply h.congr_deriv
  simp_rw [finite_reveal, ← integral_const_mul]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]

end FiniteVolume

open PercLib.Percolation.Bond hiding cluster

private noncomputable abbrev pull {V W : Type*} (i : V ↪ W) (ω : Config W) : Config V :=
  Sym2.map i ⁻¹' ω

private theorem local_pull {V W : Type*} (i : V ↪ W) (ω : Config W)
    (S : Set V) (x y : V) :
    pull i ω ∈ localConn S x y ↔ ω ∈ localConn (i '' S) (i x) (i y) := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · let k := Function.Embedding.subtype (· ∈ S)
      let h := k.trans i
      have hr : range h = i '' S := by
        ext w
        exact ⟨fun ⟨u, he⟩ => ⟨u, u.2, he⟩, fun ⟨u, hu, he⟩ => ⟨⟨u, hu⟩, he⟩⟩
      have hr' : range k = S := Subtype.range_val
      have heq : pull k (pull i ω) = pull h ω := by
        ext e
        induction e using Sym2.ind with
        | _ a b => rfl
      have hl := localConn_range_iff k (pull i ω) ⟨x, hx⟩ ⟨y, hy⟩
      have hh := localConn_range_iff h ω ⟨x, hx⟩ ⟨y, hy⟩
      rw [hr'] at hl
      rw [hr] at hh
      apply hl.trans
      change (openGraph (pull k (pull i ω))).Reachable _ _ ↔ _
      rw [heq]
      exact hh.symm
    · rw [localConn_of_notMem_right hy, localConn_of_notMem_right (by simpa using hy : i y ∉ i '' S)] ; simp
  · rw [localConn_of_notMem hx, localConn_of_notMem (by simpa using hx : i x ∉ i '' S)] ; simp

@[expose] noncomputable def cut (S : Set Site) (ω : Bond → Bool) : Bond → Bool :=
  open Classical in fun e => if ∀ z ∈ e.1, z ∈ S then ω e else false

@[expose] noncomputable def domainCluster (S : Set Site) (ω : Bond → Bool) (x : Site) : Set Site :=
  open Classical in if x ∈ S then cluster (cut S ω) x else ∅

theorem cut_le (S : Set Site) (ω : Bond → Bool) : cut S ω ≤ ω := by
  intro e
  classical
  simp only [cut]
  split_ifs <;> simp

private theorem measurable_cut (S : Set Site) : Measurable (cut S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : ∀ z ∈ e.1, z ∈ S
  · simpa only [cut, ite_eq_left he] using measurable_pi_apply (X := fun _ : Bond => Bool) e
  · simp only [cut, ite_eq_right he]
    exact measurable_const

theorem measurable_domainCluster (S : Set Site) (x : Site) :
    Measurable (fun ω => domainCluster S ω x) := by
  classical
  by_cases hx : x ∈ S
  · simpa only [domainCluster, ite_eq_left hx, Function.comp_def] using (Bridge.measurable_cluster x).comp (measurable_cut S)
  · simp [domainCluster, hx, measurable_const]

theorem domain_compl (A : Finset Site) (ω : Bond → Bool) (x : Site) :
    domainCluster (A : Set Site)ᶜ ω x = clusterOff A ω x := by
  classical
  by_cases hx : x ∈ A
  · simp [domainCluster, hx, clusterOff_of_mem hx]
  have he : cut (A : Set Site)ᶜ ω = closeAt A ω := by
    funext e
    simp only [cut, closeAt, mem_compl_iff, Finset.mem_coe]
    split_ifs <;> first | rfl | grind
  simp [domainCluster, hx, clusterOff_of_notMem hx, he]

private theorem domain_local (S : Set Site) (ω : Config Site) (x : Site) :
    domainCluster S (Bridge.toBondConfig ω) x = localCluster ω S x := by
  classical
  by_cases hx : x ∈ S
  · rw [domainCluster, ite_eq_left hx]
    ext y
    constructor
    · intro hy
      change Relation.ReflTransGen _ x y at hy
      induction hy with
      | refl => exact mem_localCluster_self ω hx
      | @tail a b hxa hab ih =>
        obtain ⟨hne, he⟩ := hab
        by_cases hin : ∀ z ∈ s(a,b), z ∈ S
        · obtain ⟨ha, hb⟩ := Sym2.forall_mem_pair.mp hin
          have hop : s(a,b) ∈ ω := (Bridge.toBondConfig_apply _ _).mp (by simpa [cut, hin] using he)
          exact localConn_trans ih ⟨ha, hb, SimpleGraph.Adj.reachable
            (show ((openGraph ω).induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from (openGraph_adj_iff ..).mpr ⟨hop, hne⟩)⟩
        · simp [cut] at he
          exact (hin (Sym2.forall_mem_pair.mpr he.1)).elim
    · rintro ⟨hx', hy, h⟩
      have hadj (a b : S) (h : ((openGraph ω).induce S).Adj a b) :
          ∃ hn : (a : Site) ≠ b, cut S (Bridge.toBondConfig ω)
            ⟨s((a : Site), (b : Site)), Sym2.mk_isDiag_iff.not.mpr hn⟩ = true := by
        obtain ⟨he, hn⟩ := (openGraph_adj_iff ω a.val b.val).mp h
        refine ⟨hn, ?_⟩
        simp [cut, Sym2.forall_mem_pair.mpr ⟨a.2,b.2⟩, Bridge.toBondConfig_apply, he]
      exact ((SimpleGraph.reachable_iff_reflTransGen ..).mp h).lift Subtype.val hadj
  · simp [domainCluster, hx, localCluster_of_notMem ω hx]

noncomputable abbrev liftMark (g : Site → ℝ) := finLift (fun A => ∑ z ∈ A, g z)

@[expose] noncomputable def domainMean (L : ℕ) (b : ℝ≥0) (g : Site → ℝ) (S : Set Site) (x : Site) :=
  ∫ ω, liftMark g (domainCluster S ω x) ∂percolationMeasure L b

@[expose] noncomputable def flux (L : ℕ) (b : ℝ≥0) (g : Site → ℝ) (S : Set Site) (C : Finset Site) :=
  ∑ a ∈ C, ∑' y, interaction L (y - a) * domainMean L b g (S \ C) y

@[expose] noncomputable def growth (L : ℕ) (b : ℝ≥0) (g : Site → ℝ) (S : Set Site) (x : Site) :=
  ∫ ω, finLift (flux L b g S) (domainCluster S ω x) ∂percolationMeasure L b

theorem domainMean_out (L : ℕ) (b : ℝ≥0) (g : Site → ℝ) {S : Set Site} {x : Site}
    (hx : x ∉ S) : domainMean L b g S x = 0 := by
  simp [domainMean, domainCluster, hx, liftMark, finLift]

private abbrev emb (S : Finset Site) := Function.Embedding.subtype (· ∈ S)

private noncomputable abbrev finiteProfile (L : ℕ) (S : Finset Site) :=
  fun e => Bridge.boxKernel L (Sym2.map (emb S) e)

private theorem finite_cluster_image (S : Finset Site) (D : Set S) (ω : Config Site) (x : S) :
    domainCluster (emb S '' D) (Bridge.toBondConfig ω) x =
      emb S '' localCluster (pull (emb S) ω) D x := by
  rw [domain_local]
  ext y
  constructor
  · intro hy
    obtain ⟨v, hv, rfl⟩ := (localCluster_subset _ _ _ hy).2
    exact ⟨v, (local_pull _ _ _ _ _).mpr hy, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (local_pull _ _ _ _ _).mp hv

private theorem lift_image (S : Finset Site) (g : Site → ℝ) (D : Set S) :
    liftMark g (emb S '' D) = ∑ z : S, D.indicator (fun z => g z) z := by
  classical
  let B := D.toFinite.toFinset
  have he : (↑(B.map (emb S)) : Set Site) = emb S '' D := by simp [B]
  rw [← he, liftMark, finLift_coe, Finset.sum_map]
  simp [B, Finset.sum_filter, Set.indicator_apply]

private theorem domainMean_finite (L : ℕ) (b : ℝ≥0) (S : Finset Site) (D : Set S)
    (g : Site → ℝ) (x : S) :
    domainMean L b g (emb S '' D) x =
      ∫ η, ∑ z : S, (localCluster η D x).indicator (fun z => g z) z
        ∂law (intensityProfile (finiteProfile L S) b) := by
  classical
  have hm : Measurable (fun ω => liftMark g (domainCluster (emb S '' D) ω x)) := ((Auxiliary52.meas_finLift (fun C : Finset Site => ∑ z ∈ C, g z)).comp
    (measurable_domainCluster (emb S '' D) x))
  unfold domainMean
  rw [Bridge.percolationMeasure_eq_map, integral_map Bridge.measurable_toBondConfig.aemeasurable hm.aestronglyMeasurable]
  simp_rw [finite_cluster_image, lift_image]
  change _ = ∫ η, _ ∂law (fun e => intensityProfile (Bridge.boxKernel L) b (Sym2.map (emb S) e))
  rw [← law_map_preimage_sym2Map, integral_map (measurable_preimage_sym2Map _).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]

private theorem domainMean_finite_row (L : ℕ) (b : ℝ≥0) (S : Finset Site) (D : Set S)
    (g : Site → ℝ) (x : S) :
    domainMean L b g (emb S '' D) x =
      ∑ z : S, (law (intensityProfile (finiteProfile L S) b)).real (localConn D x z) * g z := by
  classical
  rw [domainMean_finite, integral_finsetSum _ fun _ _ => Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro z _
  change (∫ ω, (localConn D x z).indicator (fun _ => g z) ω ∂_) = _
  rw [integral_indicator (measurableSet_localConn ..), setIntegral_const, smul_eq_mul]

private theorem emb_univ (S : Finset Site) : emb S '' Set.univ = (S : Set Site) := by
  rw [Set.image_univ]
  exact Subtype.range_val

private theorem emb_compl (S : Finset Site) (D : Set S) :
    emb S '' Dᶜ = (S : Set Site) \ (emb S '' D) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, fun ⟨z, hz, he⟩ => hx ((emb S).injective he ▸ hz)⟩
  · rintro ⟨hy, hn⟩
    exact ⟨⟨y, hy⟩, fun hm => hn ⟨⟨y,hy⟩, hm, rfl⟩, rfl⟩

open Classical in
private theorem flux_image (L : ℕ) (b : ℝ≥0) (S : Finset Site) (D : Set S) (g : Site → ℝ) :
    finLift (flux L b g S) (emb S '' D) =
      ∑ a : S, ∑ y : S, (finiteProfile L S s(a,y) : ℝ) *
        (if a ∈ D then ∑ z : S, (law (intensityProfile (finiteProfile L S) b)).real
          (localConn Dᶜ y z) * g z else 0) := by
  classical
  let B := D.toFinite.toFinset
  have he : (↑(B.map (emb S)) : Set Site) = emb S '' D := by simp [B]
  rw [← he, finLift_coe, flux, Finset.sum_map]
  simp_rw [he, ← emb_compl, ← domainMean_finite_row]
  have hs (a : S) :
      (∑' y, interaction L (y - (a : Site)) * domainMean L b g (emb S '' Dᶜ) y) =
        ∑ y : S, (finiteProfile L S s(a,y) : ℝ) * domainMean L b g (emb S '' Dᶜ) y := by
    rw [tsum_eq_sum (s := S)]
    · simp only [finiteProfile, Sym2.map_mk, Bridge.coe_boxKernel_mk]
      exact (Finset.sum_coe_sort S (fun y => interaction L (y - a) * domainMean L b g (emb S '' Dᶜ) y)).symm
    · intro y hy
      have hn : y ∉ emb S '' Dᶜ := fun ⟨v, _, h⟩ => hy (h ▸ v.2)
      rw [domainMean_out _ _ _ hn, mul_zero]
  change (∑ a ∈ B, ∑' y, interaction L (y - (a : Site)) * _) = _
  simp_rw [hs]
  rw [show B = Finset.univ.filter (· ∈ D) by ext a; simp [B], Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ D <;> simp [ha]

theorem growth_finite_deriv (L : ℕ) (S : Finset Site) (g : Site → ℝ) (x : S)
    {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => domainMean L t.toNNReal g S x) (growth L b.toNNReal g S x) b := by
  classical
  have he (t : ℝ) := domainMean_finite L t.toNNReal S univ g x
  simp only [emb_univ, localCluster_univ] at he
  simp_rw [he]
  apply (finite_deriv (finiteProfile L S) x (fun z => g z) hb).congr_deriv
  symm
  unfold growth
  have hm : Measurable (fun ω => finLift (flux L b.toNNReal g S) (domainCluster S ω x)) :=
    (Auxiliary52.meas_finLift _).comp (measurable_domainCluster _ _)
  rw [Bridge.percolationMeasure_eq_map, integral_map Bridge.measurable_toBondConfig.aemeasurable hm.aestronglyMeasurable]
  have hef := finite_cluster_image S univ
  simp only [emb_univ, localCluster_univ] at hef
  simp_rw [hef, flux_image]
  change _ = ∫ η, _ ∂law (fun e => intensityProfile (Bridge.boxKernel L) b.toNNReal (Sym2.map (emb S) e))
  rw [← law_map_preimage_sym2Map, integral_map (measurable_preimage_sym2Map _).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]

private theorem cluster_eq_of_agree {f g q : (Bond → Bool)} (hf : f ≤ q) (hg : g ≤ q) (x : Site)
    (h : ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
      f ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
      g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩) :
    cluster f x = cluster g x := by
  have htransfer (f g : (Bond → Bool)) (hf : f ≤ q)
      (h : ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
        f ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
        g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩) :
      cluster f x ⊆ cluster g x := by
    intro y hy
    change Relation.ReflTransGen _ x y at hy ⊢
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hxa hab ih =>
      have ha : a ∈ cluster q x := isUpperSet_connection x a hf hxa
      have hb : b ∈ cluster q x := isUpperSet_connection x b hf (hxa.tail hab)
      obtain ⟨hne, he⟩ := hab
      exact ih.tail ⟨hne, (h a ha b hb hne).symm.trans he⟩
  exact (htransfer f g hf h).antisymm (htransfer g f hg fun a ha b hb hne =>
    (h a ha b hb hne).symm)

private theorem eventually_cluster_eq {ι : Type*} {l : Filter ι}
    {f : ι → (Bond → Bool)} {g q : (Bond → Bool)} (hf : ∀ᶠ i in l, f i ≤ q) (hg : g ≤ q)
    (x : Site) (hfin : (cluster q x).Finite)
    (h : ∀ e : Bond, ∀ᶠ i in l, f i e = g e) :
    ∀ᶠ i in l, cluster (f i) x = cluster g x := by
  classical
  let P : Set (Site × Site) := cluster q x ×ˢ cluster q x
  have hP : P.Finite := hfin.prod hfin
  have hev : ∀ᶠ i in l, ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
      f i ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
      g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ := by
    have hpoint (p : Site × Site) :
        ∀ᶠ i in l, ∀ hab : p.1 ≠ p.2,
          f i ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
          g ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hab⟩ := by
      by_cases hne : p.1 ≠ p.2
      · exact (h ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hne⟩).mono fun _ hi _ => hi
      · exact Eventually.of_forall fun _ hi => (hne hi).elim
    filter_upwards [hP.eventually_all.mpr fun p _ => hpoint p] with i hi a ha b hb hab
    exact hi (a, b) ⟨ha, hb⟩ hab
  filter_upwards [hf, hev] with i hi hi'
  exact cluster_eq_of_agree hi hg x hi'

private noncomputable abbrev clockLaw :=
  Measure.infinitePi (fun _ : Bond => (volume : Measure unitInterval))

private noncomputable def thresholds (L : ℕ) (b : ℝ≥0) (u : Bond → unitInterval) :=
  (openSetEquiv Bond).symm {e | u e ≤ percolationProfile L b e}

private theorem thresholds_true (L : ℕ) (b : ℝ≥0) (u : Bond → unitInterval) (e : Bond) :
    thresholds L b u e = true ↔ u e ≤ percolationProfile L b e := by
  rw [← mem_openSetEquiv]
  simp [thresholds]

private theorem thresholds_law (L : ℕ) (b : ℝ≥0) :
    MeasurePreserving (thresholds L b) clockLaw (percolationMeasure L b) := by
  let H := fun u : Bond → unitInterval => {e | u e ≤ percolationProfile L b e}
  have hm : Measurable H := measurable_set_iff.mpr fun e =>
    measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply e) measurable_const)
  have hp := PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli
    (percolationProfile L b)
  refine ⟨(openSetEquiv Bond).symm.measurable.comp hm, ?_⟩
  change clockLaw.map ((openSetEquiv Bond).symm ∘ H) = _
  rw [← Measure.map_map (openSetEquiv Bond).symm.measurable hm, show clockLaw.map H = _ from hp,
    ← map_openSetEquiv_bernoulliPi, (openSetEquiv Bond).map_symm_map,
    percolationMeasure_eq_bernoulliPi]

private theorem thresholds_mono (L : ℕ) {b t : ℝ≥0} (hbt : b ≤ t) (u : Bond → unitInterval) :
    thresholds L b u ≤ thresholds L t u := by
  intro e
  refine Bool.le_iff_imp.mpr fun h => (thresholds_true ..).mpr ((thresholds_true .. |>.mp h).trans ?_)
  change (percolationProfile L b e : ℝ) ≤ (percolationProfile L t e : ℝ)
  rw [coe_percolationProfile, coe_percolationProfile]
  have hj : 0 ≤ bondRate L e := by
    obtain ⟨e, _⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact Bridge.interaction_nonneg L _
  gcongr

private theorem all_clusters_finite (L : ℕ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L t, ∀ x : Site, (cluster ω x).Finite := by
  rw [ae_all_iff]
  intro x
  have hm := Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)
  have hmass : (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L t) = susceptibility L t := by
    simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using
      lintegral_cluster_add L t 0 x (fun C => (C.encard : ℝ≥0∞))
  filter_upwards [ae_lt_top' hm.aemeasurable (hmass.trans_ne (susceptibility_lt_top ht).ne)] with ω hw
  exact Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hw)

private theorem clocks_ne (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ u ∂clockLaw, ∀ e : Bond, u e ≠ percolationProfile L b e := by
  rw [ae_all_iff]
  intro e
  exact (measurePreserving_eval_infinitePi (fun _ : Bond => (volume : Measure unitInterval)) e
    ).quasiMeasurePreserving.ae (show ∀ᵐ z ∂(volume : Measure unitInterval), z ≠ percolationProfile L b e by simp [ae_iff])

private theorem threshold_stable {ι : Type*} {l : Filter ι} {v : ι → ℝ≥0} {b : ℝ≥0}
    (hv : Tendsto v l (𝓝 b)) (L : ℕ) {u : Bond → unitInterval} {e : Bond}
    (hne : u e ≠ percolationProfile L b e) :
    ∀ᶠ i in l, thresholds L (v i) u e = thresholds L b u e := by
  have h : Tendsto (fun i => (percolationProfile L (v i) e : ℝ)) l
      (𝓝 (percolationProfile L b e : ℝ)) := by
    simp_rw [coe_percolationProfile]
    exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp
      (((NNReal.continuous_coe.tendsto b).comp hv).neg.mul_const _))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [h.eventually (lt_mem_nhds (show (u e : ℝ) < _ from hlt))] with i hi
    rw [(thresholds_true ..).mpr hlt.le, (thresholds_true ..).mpr (show u e ≤ _ from hi.le)]
  · filter_upwards [h.eventually (gt_mem_nhds (show _ < (u e : ℝ) from hgt))] with i hi
    apply Bool.eq_iff_iff.mpr
    simp only [thresholds_true, hgt.not_ge, (show ¬u e ≤ percolationProfile L (v i) e from hi.not_ge)]

private theorem domain_stable {ι : Type*} {l : Filter ι} {D : ι → Set Site} {S : Set Site}
    (hD : ∀ z, ∀ᶠ i in l, z ∈ D i ↔ z ∈ S)
    {v : ι → ℝ≥0} {b t : ℝ≥0} (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t)
    (hbt : b ≤ t) (L : ℕ) (ht : (t : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    ∀ᵐ u ∂clockLaw, ∀ᶠ i in l,
      domainCluster (D i) (thresholds L (v i) u) x = domainCluster S (thresholds L b u) x := by
  classical
  filter_upwards [clocks_ne L b, (thresholds_law L t).quasiMeasurePreserving.ae
    (all_clusters_finite L ht)] with u hne hu
  by_cases hx : x ∈ S
  · have he (e : Bond) : ∀ᶠ i in l, cut (D i) (thresholds L (v i) u) e =
        cut S (thresholds L b u) e := by
      have hfin : {z | z ∈ e.1}.Finite := e.1.toFinset.finite_toSet.subset (fun _ hz => Sym2.mem_toFinset.mpr hz)
      filter_upwards [hfin.eventually_all.mpr fun z _ => hD z,
        threshold_stable hv L (hne e)] with i hi hi'
      have hi'' : (∀ z ∈ e.1, z ∈ D i) ↔ ∀ z ∈ e.1, z ∈ S :=
        forall_congr' fun z => forall_congr' fun hz => hi z hz
      simp only [cut, hi'', hi']
    have hc := eventually_cluster_eq (hvt.mono fun i hi => (cut_le (D i) (thresholds L (v i) u)).trans
      (thresholds_mono L hi u)) ((cut_le S _).trans (thresholds_mono L hbt u)) x (hu x) he
    filter_upwards [hc, hD x] with i hi hi'
    simp [domainCluster, hi'.mpr hx, hx, hi]
  · filter_upwards [hD x] with i hi
    simp [domainCluster, hx, mt hi.mp hx]

private noncomputable abbrev size (C : Set Site) := (C.encard : ℝ≥0∞).toReal

private theorem size_integral (L : ℕ) (t : ℝ≥0) (x : Site)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun u => size (cluster (thresholds L t u) x)) clockLaw ∧
      (∫ u, size (cluster (thresholds L t u) x) ∂clockLaw) = (susceptibility L t).toReal := by
  let m := fun ω => ((cluster ω x).encard : ℝ≥0∞)
  have hm : Measurable m := Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)
  have hmass : (∫⁻ ω, m ω ∂percolationMeasure L t) = susceptibility L t := by
    simpa only [m, zero_add, (add_left_injective x).encard_image, susceptibility] using
      lintegral_cluster_add L t 0 x (fun C => (C.encard : ℝ≥0∞))
  have hfin := hmass.trans_ne (susceptibility_lt_top ht).ne
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  refine ⟨(thresholds_law L t).integrable_comp_of_integrable hi, ?_⟩
  rw [← hmass, ← integral_toReal hm.aemeasurable (ae_lt_top' hm.aemeasurable hfin)]
  rw [← (thresholds_law L t).map_eq, integral_map (thresholds_law L t).measurable.aemeasurable
    hm.ennreal_toReal.aestronglyMeasurable]

private theorem clock_integral (L : ℕ) (b : ℝ≥0) (F : (Bond → Bool) → ℝ) (hm : Measurable F) :
    (∫ ω, F ω ∂percolationMeasure L b) = ∫ u, F (thresholds L b u) ∂clockLaw := by
  rw [← (thresholds_law L b).map_eq, integral_map (thresholds_law L b).measurable.aemeasurable
    hm.aestronglyMeasurable]

private theorem domain_sub {ω q : Bond → Bool} (h : ω ≤ q) (S : Set Site) (x : Site) :
    domainCluster S ω x ⊆ cluster q x := by
  classical
  by_cases hx : x ∈ S
  · rw [domainCluster, ite_eq_left hx]
    intro z hz
    exact isUpperSet_connection x z ((cut_le S ω).trans h) hz
  · simp [domainCluster, hx]

private theorem lift_bound (g : Finset Site → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ A, ‖g A‖ ≤ A.card * K) {C B : Set Site} (h : C ⊆ B) (hf : B.Finite) :
    ‖finLift g C‖ ≤ size B * K := by
  have hf' := hf.subset h
  simp only [finLift, dite_eq_left hf', size, hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
    ENNReal.toReal_natCast]
  apply (hg _).trans (mul_le_mul_of_nonneg_right _ hK)
  exact_mod_cast Finset.card_le_card (Set.Finite.toFinset_subset_toFinset.mpr h)

private theorem sum_mark_bound {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) (C : Finset Site) :
    ‖∑ z ∈ C, g z‖ ≤ (C.card : ℝ) * 1 := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ C, (1 : ℝ) := Finset.sum_le_sum fun z _ => hg z
    _ = _ := by simp

private theorem dom_bound (L : ℕ) {b t : ℝ≥0} (hbt : b ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (S : Set Site) {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1)
    (x : Site) : ‖domainMean L b g S x‖ ≤ (susceptibility L t).toReal := by
  unfold domainMean
  have hm : Measurable (fun ω => liftMark g (domainCluster S ω x)) :=
    (Auxiliary52.meas_finLift _).comp (measurable_domainCluster _ _)
  rw [clock_integral _ _ _ hm, ← (size_integral L t x ht).2]
  apply norm_integral_le_of_norm_le (size_integral L t x ht).1
  filter_upwards [(thresholds_law L t).quasiMeasurePreserving.ae (all_clusters_finite L ht)] with u hu
  simpa only [mul_one] using lift_bound _ zero_le_one (sum_mark_bound hg)
    (domain_sub (thresholds_mono L hbt u) S x) (hu x)

private theorem varying_mean {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {D : ι → Set Site} {S : Set Site} (hD : ∀ z, ∀ᶠ i in l, z ∈ D i ↔ z ∈ S)
    {v : ι → ℝ≥0} {b t : ℝ≥0} (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t)
    (hbt : b ≤ t) (L : ℕ) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) (x : Site) :
    Tendsto (fun i => domainMean L (v i) g (D i) x) l (𝓝 (domainMean L b g S x)) := by
  have he (c : ℝ≥0) (U : Set Site) : domainMean L c g U x =
      ∫ u, liftMark g (domainCluster U (thresholds L c u) x) ∂clockLaw :=
    clock_integral L c _ ((Auxiliary52.meas_finLift _).comp (measurable_domainCluster _ _))
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => size (cluster (thresholds L t u) x))
  · apply Eventually.of_forall
    intro i
    have hm : Measurable (fun ω => liftMark g (domainCluster (D i) ω x)) :=
      (Auxiliary52.meas_finLift _).comp (measurable_domainCluster _ _)
    exact (hm.comp (thresholds_law L (v i)).measurable).aestronglyMeasurable
  · filter_upwards [hvt] with i hi
    filter_upwards [(thresholds_law L t).quasiMeasurePreserving.ae (all_clusters_finite L ht)] with u hu
    simpa only [mul_one] using lift_bound _ zero_le_one (sum_mark_bound hg)
      (domain_sub (thresholds_mono L hi u) (D i) x) (hu x)
  · exact (size_integral L t x ht).1
  · filter_upwards [domain_stable hD hv hvt hbt L ht x] with u hu
    exact tendsto_const_nhds.congr' (hu.mono fun i hi => congrArg (liftMark g) hi.symm)

private theorem rate_summable (L : ℕ) (a : Site) : Summable (fun y : Site => interaction L (y - a)) :=
  (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)

private theorem rate_one {L : ℕ} (hL : 1 ≤ L) (a : Site) :
    ∑' y : Site, interaction L (y - a) = 1 := by
  calc
    _ = ∑' y, interaction L y := (Equiv.subRight a).tsum_eq _
    _ = 1 := by rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]

private theorem flux_bound {L : ℕ} (hL : 1 ≤ L) {b t : ℝ≥0} (hbt : b ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (S : Set Site) {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1)
    (C : Finset Site) : ‖flux L b g S C‖ ≤ C.card * (susceptibility L t).toReal := by
  let M := (susceptibility L t).toReal
  have hrow (a : Site) :
      ‖∑' y, interaction L (y - a) * domainMean L b g (S \ C) y‖ ≤ M := by
    have hbnd (y : Site) : ‖interaction L (y - a) * domainMean L b g (S \ C) y‖ ≤
        interaction L (y - a) * M := by
      rw [norm_mul, Real.norm_of_nonneg (Bridge.interaction_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (dom_bound L hbt ht _ hg _) (Bridge.interaction_nonneg ..)
    have hs := (rate_summable L a).mul_right M
    have hn := (hs.of_norm_bounded hbnd).norm
    exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hbnd hs).trans_eq
      (by rw [tsum_mul_right, rate_one hL, one_mul]))
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun a (_ : a ∈ C) => hrow a)).trans_eq (by simp [M]))

private theorem varying_growth {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {D : ι → Set Site} {S : Set Site} (hD : ∀ z, ∀ᶠ i in l, z ∈ D i ↔ z ∈ S)
    {v : ι → ℝ≥0} {b t : ℝ≥0} (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t)
    (hbt : b ≤ t) {L : ℕ} (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) (x : Site) :
    Tendsto (fun i => growth L (v i) g (D i) x) l (𝓝 (growth L b g S x)) := by
  let M := (susceptibility L t).toReal
  have hflux (C : Finset Site) :
      Tendsto (fun i => flux L (v i) g (D i) C) l (𝓝 (flux L b g S C)) := by
    apply tendsto_finsetSum
    intro a _
    apply tendsto_tsum_of_dominated_convergence ((rate_summable L a).mul_right M)
    · intro y
      apply tendsto_const_nhds.mul
      apply varying_mean (t := t) _ hv hvt hbt L ht hg
      intro z
      filter_upwards [hD z] with i hi
      exact and_congr_left' hi
    · filter_upwards [hvt] with i hi y
      rw [norm_mul, Real.norm_of_nonneg (Bridge.interaction_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (dom_bound L hi ht _ hg _) (Bridge.interaction_nonneg ..)
  have hm (c : ℝ≥0) (U : Set Site) :
      Measurable (fun ω => finLift (flux L c g U) (domainCluster U ω x)) :=
    (Auxiliary52.meas_finLift _).comp (measurable_domainCluster _ _)
  simp only [growth, clock_integral _ _ _ (hm _ _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => size (cluster (thresholds L t u) x) * M)
  · exact Eventually.of_forall fun i => ((hm _ _).comp (thresholds_law L (v i)).measurable).aestronglyMeasurable
  · filter_upwards [hvt] with i hi
    filter_upwards [(thresholds_law L t).quasiMeasurePreserving.ae (all_clusters_finite L ht)] with u hu
    exact lift_bound _ ENNReal.toReal_nonneg (flux_bound hL hi ht (D i) hg)
      (domain_sub (thresholds_mono L hi u) (D i) x) (hu x)
  · exact (size_integral L t x ht).1.mul_const M
  · filter_upwards [domain_stable hD hv hvt hbt L ht x] with u hu
    let C := domainCluster S (thresholds L b u) x
    change Tendsto _ _ (𝓝 (finLift (flux L b g S) C))
    have heq : (fun i => finLift (flux L (v i) g (D i)) C) =ᶠ[l]
        (fun i => finLift (flux L (v i) g (D i)) (domainCluster (D i) (thresholds L (v i) u) x)) :=
      hu.mono fun i hi => congrArg (finLift (flux L (v i) g (D i))) hi.symm
    apply Tendsto.congr' heq
    by_cases hC : C.Finite
    · simpa only [finLift, dite_eq_left hC] using hflux hC.toFinset
    · simp only [finLift, dite_eq_right hC]
      exact tendsto_const_nhds

private theorem derivative_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (f d : ι → ℝ → ℝ) (F : ℝ → ℝ) {b t G : ℝ} (hb : 0 ≤ b) (ht : b < t)
    (hf : ∀ c ∈ Ico 0 t, Tendsto (fun i => f i c) l (𝓝 (F c)))
    (hc : ∀ i, ContinuousOn (f i) (Ico 0 t))
    (hd : ∀ i, ∀ c ∈ Ioo 0 t, HasDerivAt (f i) (d i c) c)
    (hg : Tendsto (fun p : ι × ℝ => d p.1 p.2) (l ×ˢ 𝓝 b) (𝓝 G)) :
    HasDerivWithinAt F G (Ici 0) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp hg (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff.mp hQ
  have near : ∀ᶠ c in 𝓝[Ici 0 \ {b}] b, dist c b < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ)
  filter_upwards [self_mem_nhdsWithin (s := Ici 0 \ {b}), near,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with c hmem hcb hct
  have hc0 : 0 ≤ c := hmem.1
  have hne : c ≠ b := hmem.2
  have hm {a z : ℝ} (haz : a < z) (ha : 0 ≤ a) (hz : z < t)
      (hal : b - δ < a) (hzu : z < b + δ) {i : ι} (hi : P i) :
      dist (slope (f i) a z) G ≤ ε / 2 := by
    obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_eq_slope (f i) (d i) haz
      ((hc i).mono fun v hv => ⟨ha.trans hv.1, hv.2.trans_lt hz⟩)
      (fun v hv => hd i v ⟨ha.trans_lt hv.1, hv.2.trans hz⟩)
    rw [slope_def_field, ← hw']
    apply (hPQ hi (Hδ (y := w) ?_)).le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have hlim : Tendsto (fun i => dist (slope (f i) b c) G) l (𝓝 (dist (slope F b c) G)) := by
    simp only [slope_def_field]
    exact (((hf c ⟨hc0,hct⟩).sub (hf b ⟨hb,ht⟩)).div_const _).dist tendsto_const_nhds
  apply lt_of_le_of_lt (le_of_tendsto hlim ?_) (half_lt_self hε)
  rw [Real.dist_eq, abs_lt] at hcb
  filter_upwards [hP] with i hi
  rcases lt_or_gt_of_ne hne with h | h
  · rw [slope_comm]
    exact hm h hc0 ht (by linarith [hcb.1]) (by linarith) hi
  · exact hm h hb hct (by linarith) (by linarith [hcb.2]) hi

theorem domain_deriv {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (S : Set Site) {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) (x : Site) :
    HasDerivWithinAt (fun c : ℝ => domainMean L c.toNNReal g S x)
      (growth L b g S x) (Ici 0) b := by
  classical
  by_cases hx : x ∈ S
  · obtain ⟨t', hbt', ht'⟩ := exists_between hb
    have he := ENNReal.coe_toNNReal ht'.ne_top
    let t := t'.toNNReal
    have hbt : b < t := ENNReal.coe_lt_coe.mp (he ▸ hbt')
    have ht : (t : ℝ≥0∞) < criticalIntensity L := he ▸ ht'
    let D := fun i : Finset Site => (insert x i).filter (· ∈ S)
    have hD (z : Site) : ∀ᶠ i in atTop, z ∈ D i ↔ z ∈ S := by
      filter_upwards [eventually_ge_atTop ({z} : Finset Site)] with i hi
      have hz : z ∈ i := hi (Finset.mem_singleton_self _)
      simp [D, hz]
    have hle {y : ℝ} (hy : y < t) :
        ∀ᶠ c : ℝ in 𝓝 y, c.toNNReal ≤ t :=
      (gt_mem_nhds hy).mono fun c hc => Real.toNNReal_le_iff_le_coe.mpr hc.le
    apply derivative_limit (l := atTop) (fun i (c : ℝ) => domainMean L c.toNNReal g (D i) x)
      (fun i (c : ℝ) => growth L c.toNNReal g (D i) x) _ b.coe_nonneg (show (b : ℝ) < t from hbt)
    · intro c hc
      have hct := Real.toNNReal_le_iff_le_coe.mpr hc.2.le
      exact varying_mean hD tendsto_const_nhds (Eventually.of_forall fun _ => hct) hct L ht hg x
    · intro i c hc
      apply ContinuousAt.continuousWithinAt
      exact varying_mean (fun _ => Eventually.of_forall fun _ => Iff.rfl)
        (continuous_real_toNNReal.tendsto c) (hle hc.2) (Real.toNNReal_le_iff_le_coe.mpr hc.2.le)
        L ht hg x
    · intro i c hc
      exact growth_finite_deriv L (D i) g ⟨x, by simp [D, hx]⟩ hc.1
    · have hv := (continuous_real_toNNReal.tendsto (b : ℝ)).comp
        (tendsto_snd : Tendsto Prod.snd (atTop (α := Finset Site) ×ˢ 𝓝 (b : ℝ)) (𝓝 (b : ℝ)))
      rw [Real.toNNReal_coe] at hv
      exact varying_growth (fun z => tendsto_fst.eventually (hD z)) hv
        (tendsto_snd.eventually (hle (show (b : ℝ) < t from hbt))) hbt.le hL ht hg x
  · simp only [domainMean_out L _ g hx, growth, domainCluster, ite_eq_right hx,
      finLift, Set.finite_empty, dite_eq_left, Set.Finite.toFinset_empty, flux, Finset.sum_empty,
      integral_zero]
    exact hasDerivWithinAt_const _ _ _

end Z6.Auxiliary78.Domain
