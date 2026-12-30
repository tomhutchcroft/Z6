module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Combinatorics.PivotalOrder

/-!
# Seed laws for the clock transport integrals

Uniform subcritical bounds and continuity for tested seed laws.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff Interval
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary671

noncomputable section

private abbrev Clocks := Bond → unitInterval

private abbrev clockLaw : Measure Clocks :=
  Measure.infinitePi fun _ : Bond => (volume : Measure unitInterval)

-- Use the uniform threshold coupling from FourierAttachmentFixedSetDerivativeAux.
private def threshold (L : ℕ) (b : ℝ≥0) (u : Clocks) : Bond → Bool :=
  (openSetEquiv Bond).symm {e | u e ≤ percolationProfile L b e}

private theorem threshold_true (L : ℕ) (b : ℝ≥0) (u : Clocks) (e : Bond) :
    threshold L b u e = true ↔ u e ≤ percolationProfile L b e := by
  rw [← mem_openSetEquiv]
  simp [threshold]

private theorem threshold_law (L : ℕ) (b : ℝ≥0) :
    MeasurePreserving (threshold L b) clockLaw (percolationMeasure L b) := by
  let H := fun u : Clocks => {e | u e ≤ percolationProfile L b e}
  have hm : Measurable H := measurable_set_iff.mpr fun e =>
    measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply e) measurable_const)
  refine ⟨(openSetEquiv Bond).symm.measurable.comp hm, ?_⟩
  change clockLaw.map ((openSetEquiv Bond).symm ∘ H) = _
  rw [← Measure.map_map (openSetEquiv Bond).symm.measurable hm,
    PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli,
    ← map_openSetEquiv_bernoulliPi, (openSetEquiv Bond).map_symm_map,
    percolationMeasure_eq_bernoulliPi]

private theorem threshold_mono (L : ℕ) {b t : ℝ≥0} (hbt : b ≤ t) (u : Clocks) :
    threshold L b u ≤ threshold L t u := by
  intro e
  refine Bool.le_iff_imp.mpr fun h =>
    (threshold_true ..).mpr ((threshold_true .. |>.mp h).trans ?_)
  change (percolationProfile L b e : ℝ) ≤ (percolationProfile L t e : ℝ)
  rw [coe_percolationProfile, coe_percolationProfile]
  have hj : 0 ≤ bondRate L e := by
    obtain ⟨e, _⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact Bridge.interaction_nonneg L _
  gcongr

private theorem clocks_ne (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ u ∂clockLaw, ∀ e : Bond, u e ≠ percolationProfile L b e := by
  rw [ae_all_iff]
  intro e
  exact (measurePreserving_eval_infinitePi (fun _ : Bond => (volume : Measure unitInterval)) e
    ).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂(volume : Measure unitInterval), z ≠ percolationProfile L b e by simp [ae_iff])

private theorem threshold_stable {ι : Type*} {l : Filter ι} {v : ι → ℝ≥0} {b : ℝ≥0}
    (hv : Tendsto v l (𝓝 b)) (L : ℕ) {u : Clocks} {e : Bond}
    (hne : u e ≠ percolationProfile L b e) :
    ∀ᶠ i in l, threshold L (v i) u e = threshold L b u e := by
  have h : Tendsto (fun i => (percolationProfile L (v i) e : ℝ)) l
      (𝓝 (percolationProfile L b e : ℝ)) := by
    simp_rw [coe_percolationProfile]
    exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp
      (((NNReal.continuous_coe.tendsto b).comp hv).neg.mul_const _))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [h.eventually (lt_mem_nhds (show (u e : ℝ) < _ from hlt))] with i hi
    rw [(threshold_true ..).mpr hlt.le, (threshold_true ..).mpr (show u e ≤ _ from hi.le)]
  · filter_upwards [h.eventually (gt_mem_nhds (show _ < (u e : ℝ) from hgt))] with i hi
    apply Bool.eq_iff_iff.mpr
    simp only [threshold_true, hgt.not_ge, (show ¬u e ≤ percolationProfile L (v i) e from hi.not_ge)]

private theorem cluster_agree {f g q : Bond → Bool} (hf : f ≤ q) (hg : g ≤ q) (x : Site)
    (h : ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
      f ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
      g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩) :
    cluster f x = cluster g x := by
  have htransfer (f g : Bond → Bool) (hf : f ≤ q)
      (h : ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
        f ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
        g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩) :
      cluster f x ⊆ cluster g x := by
    intro y hy
    change Relation.ReflTransGen _ x y at hy ⊢
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hxa hab ih =>
      have ha : a ∈ cluster q x := cluster_mono hf x hxa
      have hb : b ∈ cluster q x := cluster_mono hf x (hxa.tail hab)
      obtain ⟨hne, he⟩ := hab
      exact ih.tail ⟨hne, (h a ha b hb hne).symm.trans he⟩
  exact (htransfer f g hf h).antisymm (htransfer g f hg fun a ha b hb hne =>
    (h a ha b hb hne).symm)

private theorem eventually_agree {ι : Type*} {l : Filter ι} {f : ι → Bond → Bool}
    {g : Bond → Bool} {C : Set Site} (hC : C.Finite)
    (h : ∀ e : Bond, ∀ᶠ i in l, f i e = g e) :
    ∀ᶠ i in l, ∀ a ∈ C, ∀ b ∈ C, ∀ hab : a ≠ b,
      f i ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
      g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ := by
  classical
  have hp (p : Site × Site) :
      ∀ᶠ i in l, ∀ hab : p.1 ≠ p.2,
        f i ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
        g ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hab⟩ := by
    by_cases hne : p.1 ≠ p.2
    · exact (h ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hne⟩).mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ hi => (hne hi).elim
  filter_upwards [(hC.prod hC).eventually_all.mpr fun p _ => hp p] with i hi a ha b hb hab
  exact hi (a, b) ⟨ha, hb⟩ hab

private theorem closeAt_le (U : Finset Site) (η : Bond → Bool) : closeAt U η ≤ η := by
  intro e
  unfold closeAt
  split <;> simp

private theorem off_stable {ι : Type*} {l : Filter ι} {f : ι → Bond → Bool}
    {g q : Bond → Bool} (hf : ∀ᶠ i in l, f i ≤ q) (hg : g ≤ q)
    (h : ∀ e : Bond, ∀ᶠ i in l, f i e = g e) (U : Finset Site) (x : Site)
    (hx : (cluster q x).Finite) :
    ∀ᶠ i in l, clusterOff U (f i) x = clusterOff U g x := by
  classical
  by_cases hxU : x ∈ U
  · simp [clusterOff_of_mem hxU]
  simp only [clusterOff_of_notMem hxU]
  filter_upwards [hf, eventually_agree hx h] with i hi hagree
  exact cluster_agree ((closeAt_le U _).trans hi) ((closeAt_le U _).trans hg) x
    (fun a ha b hb hne => by simp only [closeAt, hagree a ha b hb hne])

private theorem size (x : Site) (k : ℕ) (L : ℕ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ η, ((cluster η x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L t) < ⊤ := by
  have h := lintegral_cluster_add L t 0 x (fun C => (C.encard : ℝ≥0∞) ^ k)
  rw [zero_add] at h
  simp_rw [(add_left_injective x).encard_image] at h
  exact h.trans_lt (volumeMoment_lt_top ht k)

private theorem off_subset {η q : Bond → Bool} (hη : η ≤ q) (U : Finset Site) (x : Site) :
    clusterOff U η x ⊆ cluster q x := by
  classical
  by_cases h : x ∈ U
  · rw [clusterOff_of_mem h]
    exact empty_subset _
  rw [clusterOff_of_notMem h]
  exact cluster_mono ((closeAt_le U _).trans hη) x

private theorem integrate_threshold {L : ℕ} (b : ℝ≥0) (F : (Bond → Bool) → ℝ≥0∞)
    (hF : AEMeasurable F (percolationMeasure L b)) :
    (∫⁻ u, F (threshold L b u) ∂clockLaw) = ∫⁻ η, F η ∂percolationMeasure L b := by
  rw [← (threshold_law L b).map_eq] at hF ⊢
  exact (lintegral_map' hF (threshold_law L b).measurable.aemeasurable).symm

private theorem varying_lintegral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ℕ} {v : ι → ℝ≥0} {b t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hb : b ≤ t) (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t)
    {F : ι → (Bond → Bool) → ℝ≥0∞} {F₀ G : (Bond → Bool) → ℝ≥0∞}
    (hF : ∀ i, AEMeasurable (F i) (percolationMeasure L (v i)))
    (hF₀ : AEMeasurable F₀ (percolationMeasure L b))
    (hG : AEMeasurable G (percolationMeasure L t))
    (hInt : (∫⁻ η, G η ∂percolationMeasure L t) ≠ ⊤)
    (hBound : ∀ᶠ i in l, ∀ f q : Bond → Bool, f ≤ q →
      (∀ x : Site, (cluster q x).Finite) → F i f ≤ G q)
    (hLim : ∀ (f : ι → Bond → Bool) (g q : Bond → Bool),
      (∀ x : Site, (cluster q x).Finite) → (∀ᶠ i in l, f i ≤ q) →
      g ≤ q → (∀ e : Bond, ∀ᶠ i in l, f i e = g e) →
      Tendsto (fun i => F i (f i)) l (𝓝 (F₀ g))) :
    Tendsto (fun i => ∫⁻ η, F i η ∂percolationMeasure L (v i)) l
      (𝓝 (∫⁻ η, F₀ η ∂percolationMeasure L b)) := by
  simp_rw [← integrate_threshold _ _ (hF _), ← integrate_threshold _ _ hF₀]
  apply tendsto_lintegral_filter_of_dominated_convergence'
    (fun u => G (threshold L t u))
  · exact Eventually.of_forall fun i =>
      (hF i).comp_quasiMeasurePreserving (threshold_law L (v i)).quasiMeasurePreserving
  · filter_upwards [hvt, hBound] with i hi hBi
    filter_upwards [(threshold_law L t).quasiMeasurePreserving.ae
      (Auxiliary45.ae_all_clusters_finite ht)] with u hu
    exact hBi _ _ (threshold_mono L hi _) hu
  · rwa [integrate_threshold _ _ hG]
  · filter_upwards [clocks_ne L b, (threshold_law L t).quasiMeasurePreserving.ae
      (Auxiliary45.ae_all_clusters_finite ht)] with u hu hfin
    exact hLim _ _ _ hfin (hvt.mono fun i hi => threshold_mono L hi u) (threshold_mono L hb u)
      (fun e => threshold_stable hv L (hu e))

private def exteriorProduct (U : Finset Site) (x y : Site) (k l : ℕ) (distinct : Bool)
    (η : Bond → Bool) : ℝ≥0∞ :=
  if distinct = true ∧ clusterOff U η x = clusterOff U η y then 0
  else ((clusterOff U η x).encard : ℝ≥0∞) ^ k * ((clusterOff U η y).encard : ℝ≥0∞) ^ l

private theorem measurable_exteriorProduct (U : Finset Site) (x y : Site) (k l : ℕ)
    (distinct : Bool) : Measurable (exteriorProduct U x y k l distinct) := by
  have hx := Auxiliary47.measurable_clusterOff' U x
  have hy := Auxiliary47.measurable_clusterOff' U y
  have heq : MeasurableSet {η | clusterOff U η x = clusterOff U η y} := by
    have he : {η | clusterOff U η x = clusterOff U η y} =
        ⋂ z : Site, {η | z ∈ clusterOff U η x ↔ z ∈ clusterOff U η y} := by
      ext η
      simp [Set.ext_iff]
    rw [he]
    exact MeasurableSet.iInter fun z =>
      ((hx (measurableSet_mem z)).inter (hy (measurableSet_mem z))).union
        ((hx (measurableSet_mem z)).compl.inter (hy (measurableSet_mem z)).compl) |>.congr
          (by ext η; simp; tauto)
  exact measurable_const.piecewise ((MeasurableSet.const _).inter heq)
    (((Bridge.measurable_coe_encard.comp hx).pow_const k).mul
      ((Bridge.measurable_coe_encard.comp hy).pow_const l))

private theorem exteriorProduct_bound {f q : Bond → Bool} (hf : f ≤ q)
    (U : Finset Site) (x y : Site) (k l : ℕ) (distinct : Bool) :
    exteriorProduct U x y k l distinct f ≤
      ((cluster q x).encard : ℝ≥0∞) ^ (k + l) + ((cluster q y).encard : ℝ≥0∞) ^ (k + l) := by
  unfold exteriorProduct
  split
  · exact bot_le
  · let a : ℝ≥0∞ := (cluster q x).encard
    let b : ℝ≥0∞ := (cluster q y).encard
    have ha := ENat.toENNReal_le.2 (Set.encard_le_encard (off_subset hf U x))
    have hb := ENat.toENNReal_le.2 (Set.encard_le_encard (off_subset hf U y))
    refine (mul_le_mul' (pow_le_pow_left' ha k) (pow_le_pow_left' hb l)).trans ?_
    rcases le_total a b with hab | hba
    · exact ((mul_le_mul' (pow_le_pow_left' hab k) (le_refl (b ^ l))).trans_eq
        (pow_add b k l).symm).trans le_add_self
    · exact ((mul_le_mul' (le_refl (a ^ k)) (pow_le_pow_left' hba l)).trans_eq
        (pow_add a k l).symm).trans le_self_add

private theorem exteriorProduct_continuous {L : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (x y : Site)
    (k l : ℕ) (d : Bool) :
    ContinuousOn (fun b => (∫⁻ η, exteriorProduct U x y k l d η ∂percolationMeasure L b).toReal)
      (Iic t) := by
  intro b hb
  let G := fun η : Bond → Bool => ((cluster η x).encard : ℝ≥0∞) ^ (k + l) +
    ((cluster η y).encard : ℝ≥0∞) ^ (k + l)
  have hG : Measurable G :=
    ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const _).add
      ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster y)).pow_const _)
  have hInt (a : ℝ≥0) (ha : (a : ℝ≥0∞) < criticalIntensity L) :
      (∫⁻ η, G η ∂percolationMeasure L a) ≠ ⊤ := by
    dsimp [G]
    have hm : Measurable (fun η : Bond → Bool => ((cluster η x).encard : ℝ≥0∞) ^ (k + l)) :=
      (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const _
    rw [lintegral_add_left hm]
    exact ENNReal.add_ne_top.2 ⟨(size x _ _ ha).ne, (size y _ _ ha).ne⟩
  have hn : (∫⁻ η, exteriorProduct U x y k l d η ∂percolationMeasure L b) ≠ ⊤ :=
    ne_top_of_le_ne_top (hInt b ((ENNReal.coe_le_coe.mpr hb).trans_lt ht))
      (lintegral_mono fun _ => exteriorProduct_bound le_rfl U x y k l d)
  apply (ENNReal.continuousAt_toReal hn).tendsto.comp
  exact varying_lintegral (v := id) ht hb (tendsto_id'.2 nhdsWithin_le_nhds) self_mem_nhdsWithin
    (fun _ => (measurable_exteriorProduct ..).aemeasurable)
    (measurable_exteriorProduct ..).aemeasurable hG.aemeasurable (hInt t ht)
    (Eventually.of_forall fun _ _ _ h _ => exteriorProduct_bound h ..)
    (fun f g q hfin hf hg he => tendsto_const_nhds.congr' (by
      filter_upwards [off_stable hf hg he U x (hfin x), off_stable hf hg he U y (hfin y)] with i hx hy
      simp only [exteriorProduct, hx, hy]))

private theorem offDeficit_continuous {L : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (k l : ℕ) (x y : Site) :
    ContinuousOn (fun b => offDeficit L b U k l x y) (Iic t) := by
  have hmoment (x : Site) (j : ℕ) :
      ContinuousOn (fun b => (offMoment L b U j x).toReal) (Iic t) := by
    simpa [offMoment, exteriorProduct] using exteriorProduct_continuous ht U x x j 0 false
  have hset : MeasurableSet {η | clusterOff U η x ≠ clusterOff U η y} := by
    have he : {η | clusterOff U η x ≠ clusterOff U η y} =
        ⋃ z : Site, {η | ¬ (z ∈ clusterOff U η x ↔ z ∈ clusterOff U η y)} := by
      ext η
      simp [Set.ext_iff]
    rw [he]
    refine MeasurableSet.iUnion fun z => ?_
    have hx := Auxiliary47.measurable_clusterOff' U x (measurableSet_mem z)
    have hy := Auxiliary47.measurable_clusterOff' U y (measurableSet_mem z)
    convert (hx.diff hy).union (hy.diff hx) using 1
    ext η
    simp
    tauto
  have he (b : ℝ≥0) : (∫⁻ η, exteriorProduct U x y k l true η ∂percolationMeasure L b) =
      ∫⁻ η in {η | clusterOff U η x ≠ clusterOff U η y},
        ((clusterOff U η x).encard : ℝ≥0∞) ^ k * ((clusterOff U η y).encard : ℝ≥0∞) ^ l
        ∂percolationMeasure L b := by
    rw [← lintegral_indicator hset]
    apply lintegral_congr
    intro η
    by_cases h : clusterOff U η x = clusterOff U η y <;> simp [exteriorProduct, h]
  simp only [offDeficit, ← he]
  exact ((hmoment x k).mul (hmoment y l)).sub (exteriorProduct_continuous ht U x y k l true)

private theorem offMoment_bound {L : ℕ} {b t : ℝ≥0} (hbt : b ≤ t) (U : Finset Site)
    (k : ℕ) (x : Site) :
    offMoment L b U k x ≤ volumeMoment L t k := by
  have hm : Measurable (fun η : Bond → Bool => ((clusterOff U η x).encard : ℝ≥0∞) ^ k) :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)).pow_const _
  have hn : Measurable (fun η : Bond → Bool => ((cluster η x).encard : ℝ≥0∞) ^ k) :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const _
  unfold offMoment
  rw [← integrate_threshold _ _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ u, ((cluster (threshold L t u) x).encard : ℝ≥0∞) ^ k ∂clockLaw := by
      refine lintegral_mono fun u => pow_le_pow_left' (ENat.toENNReal_le.2
        (Set.encard_le_encard (off_subset (threshold_mono L hbt u) U x))) k
    _ = volumeMoment L t k := by
      rw [integrate_threshold _ _ hn.aemeasurable]
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using
        lintegral_cluster_add L t 0 x (fun C => (C.encard : ℝ≥0∞) ^ k)

private theorem offDeficit_bound {L : ℕ} {b t : ℝ≥0} (hbt : b ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (k l : ℕ) (x y : Site) :
    offDeficit L b U k l x y ≤ (volumeMoment L t k).toReal * (volumeMoment L t l).toReal := by
  unfold offDeficit
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (mul_le_mul ?_ ?_
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · exact ENNReal.toReal_mono (volumeMoment_lt_top ht k).ne (offMoment_bound hbt U k x)
  · exact ENNReal.toReal_mono (volumeMoment_lt_top ht l).ne (offMoment_bound hbt U l y)

private def neighbors (L : ℕ) (F : Finset Site) (a : Site) : Finset {x : Site // x ∉ F} :=
  ((Auxiliary635.interaction_support_finite L a).preimage Subtype.val_injective.injOn).toFinset

private theorem interaction_zero {L : ℕ} {F : Finset Site} {a : Site}
    {x : {x : Site // x ∉ F}} (hx : x ∉ neighbors L F a) :
    interaction L (x.val - a) = 0 := by
  simpa [neighbors] using hx

private theorem deficit_expand (L : ℕ) (b : ℝ≥0) (F : Finset Site) (k l : ℕ+) (a c : Site) :
    clockDeficit L b F k l a c =
      ∑ x ∈ neighbors L F a, ∑ y ∈ neighbors L F c,
        interaction L (x.val - a) * interaction L (y.val - c) *
          offDeficit L b F k l x y := by
  unfold clockDeficit F18.contactSum
  rw [tsum_eq_sum (s := neighbors L F a)]
  · exact Finset.sum_congr rfl fun x _ => tsum_eq_sum fun y hy => by simp [interaction_zero hy]
  · intro x hx
    simp [interaction_zero hx]

private theorem row_le_one (L : ℕ) (hL : 1 ≤ L) (F : Finset Site) (a : Site) :
    ∑ x ∈ neighbors L F a, interaction L (x.val - a) ≤ 1 := by
  let e : {x : Site // x ∉ F} ↪ Site := ⟨_, Subtype.val_injective⟩
  have hmap := Finset.sum_map (neighbors L F a) e (fun x => interaction L (x - a))
  have hs : Summable (fun x : Site => interaction L (x - a)) :=
    (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
  have hsum : ∑' x : Site, interaction L (x - a) = 1 := by
    calc
      _ = ∑' x, interaction L x := (Equiv.subRight a).tsum_eq (interaction L)
      _ = 1 := by rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]
  exact hmap.symm.le.trans
    ((hs.sum_le_tsum ((neighbors L F a).map e) (fun x _ => Bridge.interaction_nonneg L _)).trans_eq hsum)

theorem deficit_continuous {L : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (k l : ℕ+) (a c : Site) :
    ContinuousOn (fun b => clockDeficit L b F k l a c) (Iic t) := by
  simp_rw [deficit_expand]
  exact continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ =>
    (offDeficit_continuous ht F k l x y).const_mul _

theorem deficit_bound {L : ℕ} (hL : 1 ≤ L) {b t : ℝ≥0} (hbt : b ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (k l : ℕ+) (a c : Site) :
    clockDeficit L b F k l a c ≤ (volumeMoment L t k).toReal * (volumeMoment L t l).toReal := by
  let M := (volumeMoment L t k).toReal * (volumeMoment L t l).toReal
  rw [deficit_expand]
  calc
    _ ≤ ∑ x ∈ neighbors L F a, ∑ y ∈ neighbors L F c,
          interaction L (x.val - a) * interaction L (y.val - c) * M := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      exact mul_le_mul_of_nonneg_left (offDeficit_bound hbt ht F k l x y)
        (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
    _ ≤ M := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      have hn : 0 ≤ M := by positivity
      have hc₀ : 0 ≤ ∑ y ∈ neighbors L F c, interaction L (y.val - c) :=
        Finset.sum_nonneg fun y _ => Bridge.interaction_nonneg L _
      calc
        _ ≤ 1 * ((∑ y ∈ neighbors L F c, interaction L (y.val - c)) * M) :=
          mul_le_mul_of_nonneg_right (row_le_one L hL F a) (mul_nonneg hc₀ hn)
        _ ≤ M := by
          rw [one_mul]
          exact (mul_le_mul_of_nonneg_right (row_le_one L hL F c) hn).trans_eq (one_mul _)

private theorem pivotal_le_card {η : Bond → Bool} {F : Finset Site} {a c : Site}
    (hF : cluster η 0 = (F : Set Site)) (ha : a ∈ F) (hc : c ∈ F) :
    pivotalDist η a c ≤ F.card := by
  classical
  have ha' : a ∈ cluster η 0 := hF.symm ▸ ha
  have hcluster : cluster η a = (F : Set Site) := (cluster_eq_of_mem ha').trans hF
  have hc' : c ∈ cluster η a := hcluster.symm ▸ hc
  obtain ⟨p⟩ := (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) a c).2 hc'
  let q := p.toPath.val
  have hq : q.IsPath := p.toPath.property
  have hcard : q.support.toFinset.card ≤ F.card := by
    refine Finset.card_le_card fun z hz => ?_
    have hz' : z ∈ cluster η a :=
      (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) a z).1
        ⟨q.takeUntil z (List.mem_toFinset.mp hz)⟩
    rwa [hcluster] at hz'
  calc
    _ ≤ q.edges.toFinset.card := by
      unfold pivotalDist
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard
        (show Subtype.val '' pivotalBonds η a c ⊆ (q.edges.toFinset : Set (Sym2 Site)) from
          fun _ ⟨e, he, h⟩ => h ▸ List.mem_toFinset.mpr (Auxiliary21.mem_edges q he))
        q.edges.toFinset.finite_toSet
    _ ≤ q.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support]
      exact (List.toFinset_card_le _).trans (by simp)
    _ ≤ _ := hcard

private theorem pivotal_internal {η : Bond → Bool} {a c : Site} {e : Bond}
    (he : e ∈ pivotalBonds η a c) :
    ∃ z w : Site, z ∈ cluster η a ∧ w ∈ cluster η a ∧ e.val = s(z,w) := by
  obtain ⟨p⟩ := (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) a c).2 he.2.1
  have hp := Auxiliary21.mem_edges p he
  have hs (z : Site) (hz : z ∈ p.support) : z ∈ cluster η a :=
    (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) a z).1
      ⟨p.takeUntil z hz⟩
  rcases e with ⟨e, he'⟩
  induction e using Sym2.ind with
  | _ z w => exact ⟨z, w, hs z (p.fst_mem_support_of_mem_edges hp),
      hs w (p.snd_mem_support_of_mem_edges hp), rfl⟩

private theorem pivotal_agree {f g q : Bond → Bool} (hf : f ≤ q) (hg : g ≤ q) (a c : Site)
    (h : ∀ z ∈ cluster q a, ∀ w ∈ cluster q a, ∀ hzw : z ≠ w,
      f ⟨s(z, w), Sym2.mk_isDiag_iff.not.mpr hzw⟩ =
      g ⟨s(z, w), Sym2.mk_isDiag_iff.not.mpr hzw⟩) :
    pivotalDist f a c = pivotalDist g a c := by
  classical
  have hc := cluster_agree hf hg a h
  have hu (e : Bond) :
      cluster (Function.update f e false) a = cluster (Function.update g e false) a := by
    refine cluster_agree (q := q) ((update_false_le_update_false hf e).trans ?_)
      ((update_false_le_update_false hg e).trans ?_) a ?_
    · intro r
      by_cases he : r = e <;> simp [he]
    · intro r
      by_cases he : r = e <;> simp [he]
    · intro z hz w hw hzw
      by_cases he : (⟨s(z, w), Sym2.mk_isDiag_iff.not.mpr hzw⟩ : Bond) = e
      · simp [he]
      · simp [Function.update_of_ne he, h z hz w hw hzw]
  have hp {η : Bond → Bool} (hη : η ≤ q) {e : Bond} (he : e ∈ pivotalBonds η a c) :
      f e = g e := by
    obtain ⟨z, w, hz, hw, heq⟩ := pivotal_internal he
    have hzw : z ≠ w := Sym2.mk_isDiag_iff.not.mp (heq ▸ e.property)
    have he' : (⟨s(z,w), Sym2.mk_isDiag_iff.not.mpr hzw⟩ : Bond) = e := Subtype.ext heq.symm
    simpa only [he'] using h z (cluster_mono hη _ hz) w (cluster_mono hη _ hw) hzw
  unfold pivotalDist
  congr 1
  ext e
  constructor
  · intro he
    exact ⟨hp hf he ▸ he.1, hc ▸ he.2.1, hu e ▸ he.2.2⟩
  · intro he
    exact ⟨(hp hg he).symm ▸ he.1, hc.symm ▸ he.2.1, (hu e).symm ▸ he.2.2⟩

theorem exp_volume {L : ℕ} (hL : 1 ≤ L) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ∃ r > (0 : ℝ), ∀ k : ℕ, (∫⁻ η,
      ENNReal.ofReal (((cluster η 0).ncard : ℝ) ^ k * Real.exp (r * (cluster η 0).ncard))
      ∂percolationMeasure L t) ≠ ⊤ := by
  obtain ⟨c, hc, C, hC⟩ := (subcritical_uniform_integrability hL ht).1
  let N := fun η : Bond → Bool => (cluster η 0).ncard
  have hN : Measurable N := measurable_ncard.comp (Bridge.measurable_cluster 0)
  let μ := (percolationMeasure L t).map N
  have hμ (n : ℕ) : μ {n} ≤ ENNReal.ofReal (C * Real.exp (-(c * n))) := by
    rw [Measure.map_apply hN (measurableSet_singleton n)]
    refine (measure_mono ?_).trans ((hC t le_rfl).2.1 n)
    intro η hη
    have he : N η = n := hη
    rw [← he]
    exact (cluster η 0).ncard_le_encard
  refine ⟨c / 2, half_pos hc, fun k => ?_⟩
  let f := fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ k * Real.exp (c / 2 * n))
  change (∫⁻ η, f (N η) ∂percolationMeasure L t) ≠ ⊤
  rw [← lintegral_map (measurable_of_countable f) hN, lintegral_countable']
  apply ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal
    (max C 0 * ((n : ℝ) ^ k * Real.exp (-(c / 2)) ^ n)))
  · have hr : ‖Real.exp (-(c / 2))‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left (max C 0))]
    exact ENNReal.ofReal_ne_top
  · refine tsum_le_tsum fun n => (mul_le_mul' (le_refl (f n)) (hμ n)).trans ?_
    dsimp [f]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((n : ℝ) ^ k * Real.exp (c / 2 * n)) *
          (max C 0 * Real.exp (-(c * n))) := by gcongr; exact le_max_left _ _
      _ = _ := by
        rw [show -(c / 2) = -c / 2 by ring]
        calc _ = max C 0 * ((n : ℝ) ^ k * (Real.exp (c / 2 * n) * Real.exp (-(c * n)))) := by ring
             _ = _ := by rw [← Real.exp_add]; congr 3; ring

@[expose] def seedValue (W : Finset Site → Site → Site → ℝ≥0∞) (φ : ℕ → ℝ≥0∞)
    (η : Bond → Bool) (F : Finset Site) : ℝ≥0∞ :=
  (∑ a ∈ F, ∑ c ∈ F, W F a c * φ (pivotalDist η a c)) / (F.card : ℝ≥0∞)

private theorem measurable_seedValue (W : Finset Site → Site → Site → ℝ≥0∞)
    (φ : ℕ → ℝ≥0∞) (F : Finset Site) :
    Measurable (fun η => seedValue W φ η F) :=
  (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    (measurable_of_countable φ |>.comp (Auxiliary635.measurable_pivotalDist_aux a c)).const_mul _).div_const _

private theorem mixing_sum {L : ℕ} {b : ℝ≥0} (F : Finset Site) (a c : Site)
    (φ : ℕ → ℝ≥0∞) (hφ : ∀ N, φ N ≠ ⊤) :
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
        ∑' N : ℕ, F18.seedClockMass L b F E a c N * φ N =
      ∫⁻ η in {η | cluster η 0 = (F : Set Site)}, φ (pivotalDist η a c) / (F.card : ℝ≥0∞)
        ∂percolationMeasure L b := by
  classical
  let A := fun η : Bond → Bool => (TreeWitnesses.toBonds F.sym2).filter (fun e => η e = true)
  let D := fun η : Bond → Bool => pivotalDist η a c
  let S := {η : Bond → Bool | cluster η 0 = (F : Set Site)}
  have hm (E : Finset Bond) : MeasurableSet {η | A η = E} := by
    have he : {η | A η = E} = ⋂ e : Bond,
        {η | (e ∈ TreeWitnesses.toBonds F.sym2 ∧ η e = true) ↔ e ∈ E} := by
      ext η
      simp [A, Finset.ext_iff]
    rw [he]
    refine MeasurableSet.iInter fun e => ?_
    have hs : MeasurableSet {η : Bond → Bool | η e = true} :=
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    by_cases h₁ : e ∈ TreeWitnesses.toBonds F.sym2 <;> by_cases h₂ : e ∈ E
    · simpa only [h₁, h₂, true_and, iff_true] using hs
    · simpa only [h₁, h₂, true_and, iff_false, ← Set.compl_ofPred] using hs.compl
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  have hS : MeasurableSet S := measurableSet_cluster_eq 0 _
  let test (E : Finset Bond) (N : ℕ) (η : Bond → Bool) : ℝ≥0∞ :=
    if A η = E ∧ D η = N then φ N / (F.card : ℝ≥0∞) else 0
  have htest (E : Finset Bond) (N : ℕ) : Measurable (test E N) := by
    have hs : MeasurableSet {η | A η = E ∧ D η = N} :=
      (hm E).inter ((Auxiliary635.measurable_pivotalDist_aux a c) (measurableSet_singleton N))
    exact measurable_const.piecewise hs measurable_const
  have hmass (E : Finset Bond) (N : ℕ) :
      F18.seedClockMass L b F E a c N * φ N =
        ∫⁻ η in S, test E N η ∂percolationMeasure L b := by
    unfold F18.seedClockMass rootBracket
    rw [← lintegral_mul_const' _ _ (hφ N)]
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro η
    by_cases hη : η ∈ S
    · have he : cluster η 0 = (F : Set Site) := hη
      rw [indicator_of_mem hη, he]
      dsimp only
      rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe]
      change ((if F = F ∧ A η = E ∧ D η = N then (1 : ℝ≥0∞) else 0) / F.card) * φ N =
        test E N η
      by_cases h : A η = E ∧ D η = N <;> simp [test, h, div_eq_mul_inv, mul_comm]
    · rw [indicator_of_notMem hη]
      have he : finLift (fun K : Finset Site =>
          if K = F ∧ A η = E ∧ D η = N then (1 : ℝ≥0∞) else 0) (cluster η 0) = 0 := by
        by_cases hf : (cluster η 0).Finite
        · have hne : hf.toFinset ≠ F := fun h => hη (hf.coe_toFinset.symm.trans (congrArg _ h))
          simp [finLift, hf, hne]
        · simp [finLift, hf]
      change (finLift _ (cluster η 0) / _ * φ N) = 0
      rw [he]
      simp
  simp_rw [hmass, ← lintegral_tsum (fun N => (htest _ N).aemeasurable)]
  rw [← lintegral_finsetSum' _ (fun E _ => AEMeasurable.tsum fun N => (htest E N).aemeasurable)]
  refine lintegral_congr fun η => ?_
  have hA : A η ∈ (TreeWitnesses.toBonds F.sym2).powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_eq_single (A η)]
  · rw [tsum_eq_single (D η)]
    · simp [test, D]
    · intro N hN
      simp [test, Ne.symm hN]
  · intro E _ hE
    simp [test, Ne.symm hE]
  · exact fun h => (h hA).elim

theorem seed_lintegral {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Finset Site → ℕ → α) (W : Finset Site → Site → Site → ℝ≥0∞)
    (ψ : α → ℝ≥0∞) (hψ : ∀ x, ψ x ≠ ⊤) :
    (∫⁻ x, ψ x ∂F18.seedClockSum L b (fun F _ a c N => W F a c • Measure.dirac (p F N))) =
      ∫⁻ η, finLift (fun F => seedValue W (fun N => ψ (p F N)) η F) (cluster η 0)
        ∂percolationMeasure L b := by
  rw [lintegral_congr_ae (ae_eq_tsum_indicator_cluster hb
    (fun η K => finLift (fun F => seedValue W (fun N => ψ (p F N)) η F) K))]
  simp only [finLift_coe]
  rw [lintegral_tsum fun F => ((measurable_seedValue W _ F).indicator
    (measurableSet_cluster_eq 0 _)).aemeasurable]
  unfold F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, lintegral_indicator (measurableSet_cluster_eq 0 _)]
  refine tsum_congr fun F => ?_
  have hm (a c : Site) : Measurable (fun η => W F a c * ψ (p F (pivotalDist η a c)) /
      (F.card : ℝ≥0∞)) := by
    apply Measurable.div_const
    exact ((measurable_of_countable (fun N => ψ (p F N))).comp
      (Auxiliary635.measurable_pivotalDist_aux a c)).const_mul _
  have hr : (fun η => seedValue W (fun N => ψ (p F N)) η F) =
      fun η => ∑ a ∈ F, ∑ c ∈ F, W F a c * ψ (p F (pivotalDist η a c)) /
        (F.card : ℝ≥0∞) := by
    funext η
    simp only [seedValue, div_eq_mul_inv, Finset.sum_mul]
  rw [hr, lintegral_finsetSum' _ (fun a _ => (Finset.measurable_sum _ fun c _ => hm a c).aemeasurable)]
  simp_rw [lintegral_finsetSum' _ (fun c _ => (hm _ c).aemeasurable)]
  -- Move the ordered contacts to the outside of the sum over internal patterns.
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [show ∀ E N, F18.seedClockMass L b F E a c N * (W F a c * ψ (p F N)) =
      W F a c * (F18.seedClockMass L b F E a c N * ψ (p F N)) by
        intro E N; ac_rfl,
    ENNReal.tsum_mul_left, ← Finset.mul_sum, mixing_sum F a c _ (fun _ => hψ _)]
  simp only [div_eq_mul_inv, mul_assoc]
  have hm' : Measurable (fun η : Bond → Bool =>
      ψ (p F (pivotalDist η a c)) * (F.card : ℝ≥0∞)⁻¹) :=
    ((measurable_of_countable (fun N => ψ (p F N))).comp
      (Auxiliary635.measurable_pivotalDist_aux a c)).mul_const _
  exact (lintegral_const_mul _ hm').symm

private theorem seed_bound {C D r : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    {f q : Bond → Bool} (hf : f ≤ q) (hq : (cluster q 0).Finite)
    (W : Finset Site → Site → Site → ℝ≥0∞) (φ : ℕ → ℝ≥0∞)
    (hW : ∀ F : Finset Site, F.Nonempty → ∀ a c, W F a c ≤ ENNReal.ofReal (C * F.card))
    (hφ : ∀ N, φ N ≤ ENNReal.ofReal (D * Real.exp (r * N))) :
    finLift (fun F => seedValue W φ f F) (cluster f 0) ≤
      ENNReal.ofReal (C * D) * ENNReal.ofReal
        (((cluster q 0).ncard : ℝ) ^ 3 * Real.exp (r * (cluster q 0).ncard)) := by
  classical
  have hsub := cluster_mono hf 0
  let F := (hq.subset hsub).toFinset
  have hF : cluster f 0 = (F : Set Site) := (Set.Finite.coe_toFinset _).symm
  have hF₀ : 0 ∈ (F : Set Site) := hF ▸ mem_cluster_self f 0
  have hne : F.Nonempty := ⟨0, hF₀⟩
  have hc : F.card ≤ (cluster q 0).ncard := by
    rw [← Set.ncard_coe_finset, ← hF]
    exact Set.ncard_le_ncard hsub hq
  rw [hF, finLift_coe, seedValue, div_eq_mul_inv]
  have hcard : (1 : ℝ≥0∞) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr hne
  apply (mul_le_of_le_one_right' (ENNReal.inv_le_one.2 hcard)).trans
  calc
    _ ≤ ∑ _a ∈ F, ∑ _c ∈ F,
        ENNReal.ofReal (C * F.card) * ENNReal.ofReal (D * Real.exp (r * F.card)) := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc' =>
        mul_le_mul' (hW F hne a c) ((hφ _).trans (ENNReal.ofReal_le_ofReal ?_))
      gcongr
      exact_mod_cast pivotal_le_card hF ha hc'
    _ = ENNReal.ofReal (C * D) * ENNReal.ofReal ((F.card : ℝ) ^ 3 * Real.exp (r * F.card)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hh : (F.card : ℝ≥0∞) = ENNReal.ofReal (F.card : ℝ) := (ENNReal.ofReal_natCast _).symm
      rw [hh, ← ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg F.card)),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ← ENNReal.ofReal_mul (mul_nonneg hC hD)]
      congr 1
      ring
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hc' : (F.card : ℝ) ≤ (cluster q 0).ncard := by exact_mod_cast hc
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc' _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc' hr)) (Real.exp_pos _).le
        (by positivity)

theorem seed_expectation_regular {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {v : X → ℝ≥0} {L : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {r : ℝ} (hr : 0 ≤ r)
    (hExp : (∫⁻ η, ENNReal.ofReal
      (((cluster η 0).ncard : ℝ) ^ 3 * Real.exp (r * (cluster η 0).ncard))
      ∂percolationMeasure L t) ≠ ⊤)
    (hv : ContinuousOn v S) (hvt : ∀ x ∈ S, v x ≤ t)
    (W : X → Finset Site → Site → Site → ℝ≥0∞) (φ : X → ℕ → ℝ≥0∞)
    (hW : ∀ F a c, ContinuousOn (fun x => W x F a c) S)
    (hφ : ∀ N, ContinuousOn (fun x => φ x N) S)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hWB : ∀ x ∈ S, ∀ F : Finset Site, F.Nonempty → ∀ a c,
      W x F a c ≤ ENNReal.ofReal (C * F.card))
    (hφB : ∀ x ∈ S, ∀ N, φ x N ≤ ENNReal.ofReal (D * Real.exp (r * N))) :
    let J := fun x => ∫⁻ η, finLift (fun F => seedValue (W x) (φ x) η F) (cluster η 0)
      ∂percolationMeasure L (v x)
    ContinuousOn J S ∧ ∀ x ∈ S, J x ≠ ⊤ := by
  intro J
  let G := fun η : Bond → Bool => ENNReal.ofReal (C * D) * ENNReal.ofReal
    (((cluster η 0).ncard : ℝ) ^ 3 * Real.exp (r * (cluster η 0).ncard))
  have hGn : Measurable (fun η : Bond → Bool => (cluster η 0).ncard) :=
    measurable_ncard.comp (Bridge.measurable_cluster 0)
  have hG : Measurable G := (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (C * D) *
    ENNReal.ofReal ((n : ℝ) ^ 3 * Real.exp (r * n)))).comp hGn
  have hGi : (∫⁻ η, G η ∂percolationMeasure L t) ≠ ⊤ := by
    dsimp [G]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hExp
  have hmeas (x : X) (hx : x ∈ S) :
      AEMeasurable (fun η => finLift (fun F => seedValue (W x) (φ x) η F) (cluster η 0))
        (percolationMeasure L (v x)) :=
    aemeasurable_comp_cluster ((ENNReal.coe_le_coe.mpr (hvt x hx)).trans_lt ht)
      (fun F => by simpa only [finLift_coe] using measurable_seedValue (W x) (φ x) F)
  refine ⟨?_, ?_⟩
  · -- Work on the subtype so each varying expectation is subcritical.
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt]
    apply varying_lintegral (v := fun y : S => v y) ht (hvt x x.property)
      ((continuousOn_iff_continuous_domRestrict.mp hv).tendsto x)
      (Eventually.of_forall fun y => hvt y y.property)
      (fun y => hmeas y y.property) (hmeas x x.property) hG.aemeasurable hGi
      (Eventually.of_forall fun y f q hf hq =>
        seed_bound hC hD hr hf (hq 0) _ _ (hWB y y.property) (hφB y y.property))
    intro f g q hq hf hg he
    classical
    let F := ((hq 0).subset (cluster_mono hg 0)).toFinset
    have hF : cluster g 0 = (F : Set Site) := (Set.Finite.coe_toFinset _).symm
    have hst : ∀ᶠ i in 𝓝 x, cluster (f i) 0 = (F : Set Site) ∧
        ∀ a ∈ F, ∀ c ∈ F, pivotalDist (f i) a c = pivotalDist g a c := by
      filter_upwards [hf, eventually_agree (hq 0) he] with i hi ha
      refine ⟨(cluster_agree hi hg 0 ha).trans hF, fun a hFa c _ => pivotal_agree hi hg a c ?_⟩
      have hqa : a ∈ cluster q 0 := cluster_mono hg 0 (hF.symm ▸ hFa)
      rwa [cluster_eq_of_mem hqa]
    have hzero : 0 ∈ (F : Set Site) := hF ▸ mem_cluster_self g 0
    have hcard : (F.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨0, hzero⟩).ne'
    have hlim (a c : Site) :
        Tendsto (fun i : S => W i F a c * φ i (pivotalDist g a c)) (𝓝 x)
          (𝓝 (W x F a c * φ x (pivotalDist g a c))) :=
      ENNReal.Tendsto.mul ((continuousOn_iff_continuous_domRestrict.mp (hW F a c)).tendsto x)
        (Or.inr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hφB x x.property _)))
        ((continuousOn_iff_continuous_domRestrict.mp (hφ (pivotalDist g a c))).tendsto x)
        (Or.inr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (hWB x x.property F ⟨0, hzero⟩ a c)))
    have hlim' : Tendsto (fun i : S => seedValue (W i) (φ i) g F) (𝓝 x)
        (𝓝 (seedValue (W x) (φ x) g F)) := by
      simp only [seedValue, div_eq_mul_inv]
      exact ENNReal.Tendsto.mul_const (tendsto_finsetSum _ fun a _ =>
        tendsto_finsetSum _ fun c _ => hlim a c) (Or.inr (ENNReal.inv_ne_top.mpr hcard))
    rw [hF, finLift_coe]
    apply hlim'.congr'
    filter_upwards [hst] with i hi
    rw [hi.1, finLift_coe]
    unfold seedValue
    congr 1
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
    rw [hi.2 a ha c hc]
  · intro x hx
    rw [show J x = _ from (integrate_threshold _ _ (hmeas x hx)).symm]
    apply ne_top_of_le_ne_top (b := ∫⁻ u, G (threshold L t u) ∂clockLaw)
    · rwa [integrate_threshold _ _ hG.aemeasurable]
    · apply lintegral_mono_ae
      filter_upwards [(threshold_law L t).quasiMeasurePreserving.ae
        (Auxiliary45.ae_all_clusters_finite ht)] with u hu
      exact seed_bound hC hD hr (threshold_mono L (hvt x hx) u) (hu 0) _ _
        (hWB x hx) (hφB x hx)

end

end Auxiliary671
end Z6
