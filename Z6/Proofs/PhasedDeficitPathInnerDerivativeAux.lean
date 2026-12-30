module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.ClusterShapeScoreDifference
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux
import all Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.BackwardAdditiveMarkDissipationAux
public import Z6.Evolution.DeficitPositivity
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.ExactPositiveDeficitPathHierarchyAux
import all Z6.Evolution.FourierAttachmentFixedSetDerivative
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # The exterior law along a distinct cluster path -/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary545
noncomputable section
open Auxiliary93
abbrev Site := Fin 6 → ℤ
abbrev Tuple (n : ℕ) := Fin n → Finset Site

abbrev Block := Finset Site
abbrev Space := EuclideanSpace ℝ (Fin 6)
variable {L n : ℕ} {b : ℝ≥0}

open Auxiliary78.Domain
variable {t : ℝ≥0} {A B U X Y : Block}
abbrev sz (B : Block) : ℝ := B.card
def w (L : ℕ) (A B : Block) := (mergeRate L A B).toReal
def p (L : ℕ) (b : ℝ≥0) (U B : Block) := (shapeProb L b U B).toReal
def q (L : ℕ) (b : ℝ≥0) (U A B : Block) := p L b U B * w L A B
def T (L : ℕ) (b : ℝ≥0) (U A : Block) (f : Block → ℂ) :=
  ∑' B, (q L b U A B : ℂ) * f B
def sites (L : ℕ) (U A : Block) := (Auxiliary47.attachCandidates L A).filter (· ∉ U)
def M (L : ℕ) (t : ℝ≥0) (k : ℕ) := (volumeMoment L t k).toReal
theorem mp (L : ℕ) (t : ℝ≥0) (k : ℕ) : 0 ≤ M L t k := ENNReal.toReal_nonneg
theorem qp (L : ℕ) (t : ℝ≥0) (U A B : Block) : 0 ≤ q L t U A B :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
theorem valid (h : q L b U A B ≠ 0) : Disjoint B U ∧ B.Nonempty := by
  constructor
  · by_contra hd; simp [q,p,shapeProb_eq_zero hd] at h
  · by_contra hn; simp [q,p,Finset.not_nonempty_iff_eq_empty.mp hn] at h
theorem ws (L : ℕ) (A B : Block) : w L A B = w L B A := by
  unfold w; rw [Auxiliary45.mergeRate_symm]
theorem wsum (L : ℕ) (A B : Block) : w L A B = ∑ x ∈ B, attachWeight L A x := by
  rw [w,Auxiliary49.mergeRate_finite_left, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal (attachWeight_nonneg ..),Finset.sum_attach]
theorem sq (L : ℕ) (b : ℝ≥0) (U A B : Block) : q L b U A B =
    ∑ x ∈ sites L U A, if x ∈ B then p L b U B * attachWeight L A x else 0 := by
  by_cases hd : Disjoint B U
  · rw [q, wsum, Finset.mul_sum, ← Finset.sum_filter]
    symm; apply Finset.sum_subset (by simp [Finset.subset_iff])
    intro x hx hn
    have hh := Finset.disjoint_left.mp hd hx
    simp [sites,hh,hx] at hn
    rw [Auxiliary47.attachWeight_zero_of_notMem _ _ _ hn, mul_zero]
  · simp [q,p,shapeProb_eq_zero hd]
theorem sites_le (hL : 1 ≤ L) (U A : Block) :
    ∑ x ∈ sites L U A, attachWeight L A x ≤ sz A :=
  (Auxiliary78.weight_summable L A).sum_le_tsum _ (fun _ _ => attachWeight_nonneg ..) |>.trans_eq
    (Auxiliary78.weight_total hL A)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem site_series (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A : Block) (f : Block → E)
    (hi : ∀ x ∉ U, Integrable (fun ω => finLift f (clusterOff U ω x)) (percolationMeasure L b)) :
    HasSum (fun B => q L b U A B • f B)
      (∑ x ∈ sites L U A, attachWeight L A x • ∫ ω, finLift f (clusterOff U ω x) ∂percolationMeasure L b) := by
  let μ := percolationMeasure L b
  have hs (x) (hx : x ∈ sites L U A) :
      HasSum (fun B => (if x ∈ B then p L b U B * attachWeight L A x else 0) • f B)
        (attachWeight L A x • ∫ ω, finLift f (clusterOff U ω x) ∂μ) := by
    have hu := (Finset.mem_filter.mp hx).2
    let S (B : Block) := {ω | clusterOff U ω x = (B : Set Site)}
    have hm B : MeasurableSet (S B) := Auxiliary47.measurable_clusterOff' U x (measurableSet_singleton _)
    have hd : Pairwise (Function.onFun Disjoint S) := fun _ _ hn =>
      Set.disjoint_left.mpr fun _ h h' => hn (Finset.coe_inj.mp (Eq.trans (Eq.symm h) h'))
    have hcov : (⋃ B, S B) =ᵐ[μ] univ := by
      filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
      have hf := (hw x).subset (domain_sub (le_refl ω) (U : Set Site)ᶜ x)
      rw [domain_compl] at hf
      simp only [mem_iUnion, S, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨_,hf.coe_toFinset.symm⟩
    have h := hasSum_integral_iUnion hm hd (hi x hu).integrableOn
    rw [setIntegral_congr_set hcov, setIntegral_univ] at h
    refine (h.const_smul (attachWeight L A x)).congr_fun fun B => ?_
    by_cases hxB : x ∈ B
    · have he : μ.real (S B) = p L b U B := by simp [p,shapeProb,mem_shape_event hxB,S,μ,measureReal_def]
      rw [ite_eq_left hxB, setIntegral_congr_fun (hm B) (g := fun _ => f B) (by
        intro ω hω; dsimp; rw [show clusterOff U ω x = _ from hω,finLift_coe]), setIntegral_const,he,
        smul_smul,mul_comm]
    · have hz : S B = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hxB (by
        have h := mem_cluster_self (closeAt U ω) x
        rw [← clusterOff_of_notMem hu, show clusterOff U ω x = _ from hω] at h
        exact h)
      simp [hz,hxB]
  exact (hasSum_sum hs).congr_fun fun B => by rw [sq, Finset.sum_smul]

private theorem moment (ht : (t : ℝ≥0∞) < criticalIntensity L) (x : Site) (k : ℕ) :
    Integrable (fun ω => size (cluster ω x) ^ k) (percolationMeasure L t) ∧
    (∫ ω, size (cluster ω x) ^ k ∂percolationMeasure L t) = M L t k := by
  have hm := (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const k
  have he : (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L t) = volumeMoment L t k := by
    simpa only [zero_add,(add_left_injective x).encard_image,volumeMoment] using
      lintegral_cluster_add L t 0 x (fun C => (C.encard : ℝ≥0∞)^k)
  have hn := he.trans_ne (volumeMoment_lt_top ht k).ne
  simpa only [size,Function.comp_apply,ENNReal.toReal_pow,he,M] using
    And.intro (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn)
      (integral_toReal hm.aemeasurable (ae_lt_top' hm.aemeasurable hn))
omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem lift_le {f : Block → E} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf : ∀ B, ‖f B‖ ≤ C * sz B ^ k) {ω η : Config} (hw : ω ≤ η) (U : Block)
    (x : Site) (hη : (cluster η x).Finite) :
    ‖finLift f (clusterOff U ω x)‖ ≤ C * size (cluster η x) ^ k := by
  have h := domain_sub hw (U : Set Site)ᶜ x
  rw [domain_compl] at h
  have hd := hη.subset h
  rw [finLift, dite_eq_left hd]
  refine (hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold sz; positivity) ?_ k) hC)
  rw [size,hη.encard_eq_coe_toFinset_card,ENat.toENNReal_coe,ENNReal.toReal_natCast]
  exact_mod_cast Finset.card_le_card (show hd.toFinset ⊆ hη.toFinset from
    fun _ hx => hη.mem_toFinset.mpr (h (hd.mem_toFinset.mp hx)))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem lint (hb : (b : ℝ≥0∞) < criticalIntensity L) {f : Block → E} {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hf : ∀ B, ‖f B‖ ≤ C * sz B ^ k) (U : Block) (x : Site) :
    Integrable (fun ω => finLift f (clusterOff U ω x)) (percolationMeasure L b) :=
  ((moment hb x k).1.const_mul C).mono'
    ((Auxiliary52.meas_finLift _).comp (Auxiliary47.measurable_clusterOff' _ _)).aestronglyMeasurable
    ((Auxiliary45.ae_all_clusters_finite hb).mono fun _ hw => lift_le hC hf le_rfl U x (hw x))

theorem subcrit (hbt : b ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
theorem qm (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U A : Block) (k : ℕ) :
    Summable (fun B => q L b U A B * sz B ^ k) ∧
    (∑' B, q L b U A B * sz B ^ k) ≤ sz A * M L t k := by
  let f := fun B => sz B ^ k
  have hf (B) : ‖f B‖ ≤ 1 * sz B ^ k := by simp [f,sz]
  have hb := subcrit hbt ht
  have hs := site_series hb U A f (fun x _ => lint hb zero_le_one hf U x)
  simp only [smul_eq_mul] at hs
  refine ⟨hs.summable, hs.tsum_eq.le.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sites_le hL U A) (mp L t k))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (attachWeight_nonneg ..)
  have hi := moment ht x k
  rw [clock_integral L b (fun ω => finLift f (clusterOff U ω x)) ((Auxiliary52.meas_finLift _).comp (Auxiliary47.measurable_clusterOff' _ _)),
    ← hi.2, clock_integral L t (fun ω => size (cluster ω x) ^ k) (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).ennreal_toReal).pow_const k)]
  refine integral_mono_ae ((thresholds_law L b).integrable_comp_of_integrable
    (lint hb zero_le_one hf U x)) ((thresholds_law L t).integrable_comp_of_integrable hi.1) ?_
  filter_upwards [(thresholds_law L t).quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite ht)] with u hu
  simpa only [one_mul] using (le_abs_self _).trans (lift_le zero_le_one hf (thresholds_mono L hbt u) U x (hu x))
theorem series (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U A : Block) {f : Block → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf : ∀ B, ‖f B‖ ≤ C * sz B ^ k) :
    HasSum (fun B => (q L b U A B : ℂ) * f B) (T L b U A f) ∧
      ‖T L b U A f‖ ≤ C * (sz A * M L t k) := by
  have hm := qm hL ht hbt U A k
  have hs := hm.1.mul_left C
  have he B : ‖(q L b U A B : ℂ) * f B‖ ≤ C * (q L b U A B * sz B ^ k) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (qp ..), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf B) (qp ..)
  have h := Summable.of_norm_bounded hs he
  refine ⟨h.hasSum, (norm_tsum_le_tsum_norm h.norm).trans ((h.norm.tsum_le_tsum he hs).trans ?_)⟩
  rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hm.2 hC

theorem siteT (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A : Block) (f : Block → ℂ)
    (hi : ∀ x ∉ U, Integrable (fun ω => finLift f (clusterOff U ω x)) (percolationMeasure L b)) :
    T L b U A f = ∑ x ∈ sites L U A, (attachWeight L A x : ℂ) *
      ∫ ω, finLift f (clusterOff U ω x) ∂percolationMeasure L b := by
  simpa only [Complex.real_smul,T] using (site_series hb U A f hi).tsum_eq

theorem vary {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t) (hv : Tendsto v l (𝓝 b))
    (hvt : ∀ᶠ i in l, v i ≤ t) (U A : Block) {f : ι → Block → ℂ} {g : Block → ℂ}
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hf : ∀ᶠ i in l, ∀ B, ‖f i B‖ ≤ C * sz B ^ k)
    (hg : ∀ B, ‖g B‖ ≤ C * sz B ^ k) (he : ∀ B, Tendsto (fun i => f i B) l (𝓝 (g B))) :
    Tendsto (fun i => T L (v i) U A (f i)) l (𝓝 (T L b U A g)) := by
  let H (a : ℝ≥0) (r : Block → ℂ) x := fun u => finLift r (clusterOff U (thresholds L a u) x)
  have eq (a : ℝ≥0) (ha : a ≤ t) (r : Block → ℂ) (hr : ∀ B, ‖r B‖ ≤ C * sz B ^ k) :
      T L a U A r = ∑ x ∈ sites L U A, (attachWeight L A x : ℂ) * ∫ u, H a r x u ∂clockLaw := by
    rw [siteT (subcrit ha ht) U A r (fun x _ => lint (subcrit ha ht) hC hr U x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (thresholds_law L a).map_eq,integral_map (thresholds_law L a).measurable.aemeasurable
      (show AEStronglyMeasurable (fun ω => finLift r (clusterOff U ω x)) _ from
        ((Auxiliary52.meas_finLift _).comp (Auxiliary47.measurable_clusterOff' _ _)).aestronglyMeasurable)]
  rw [eq b hbt g hg]
  refine Tendsto.congr' (f₁ := fun i => ∑ x ∈ sites L U A, (attachWeight L A x : ℂ) *
    ∫ u, H (v i) (f i) x u ∂clockLaw) (by filter_upwards [hvt,hf] with i hi hh using (eq _ hi _ hh).symm) ?_
  refine tendsto_finsetSum _ fun x _ => Tendsto.const_mul _ ?_
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => C * size (cluster (thresholds L t u) x) ^ k)
  · exact Eventually.of_forall fun i => (((Auxiliary52.meas_finLift (f i)).comp
      (Auxiliary47.measurable_clusterOff' U x)).comp (thresholds_law L (v i)).measurable).aestronglyMeasurable
  · filter_upwards [hvt,hf] with i hi hh
    filter_upwards [(thresholds_law L t).quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite ht)] with u hu
    exact lift_le hC hh (thresholds_mono L hi u) U x (hu x)
  · exact ((thresholds_law L t).integrable_comp_of_integrable (moment ht x k).1).const_mul _
  · have h := domain_stable (D := fun _ => (U : Set Site)ᶜ) (S := (U : Set Site)ᶜ)
      (fun _ => Eventually.of_forall fun _ => Iff.rfl) hv hvt hbt L ht x
    simp only [domain_compl] at h
    filter_upwards [h] with u hu
    refine Tendsto.congr' (f₁ := fun i => H b (f i) x u) (by filter_upwards [hu] with i hi; simp [H,hi]) ?_
    unfold H finLift
    split <;> [exact he _; exact tendsto_const_nhds]

def R (L : ℕ) (U A : Block) := ∑ x ∈ sites L U A, attachWeight L A x
theorem row (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A : Block) :
    HasSum (q L b U A) (R L U A) := by
  have he (x : Site) (hx : x ∉ U) :
      (fun ω => finLift (fun _ => (1:ℝ)) (clusterOff U ω x)) =ᵐ[percolationMeasure L b] fun _ => 1 := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    have hf := (hw x).subset (domain_sub (le_refl ω) (U : Set Site)ᶜ x)
    rw [domain_compl] at hf; simp [finLift,hf]
  have h := site_series hb U A (fun _ => (1:ℝ)) (fun x hx => (integrable_const 1).congr (he x hx).symm)
  simp only [smul_eq_mul,mul_one] at h
  convert h using 1
  exact Finset.sum_congr rfl fun x hx => by rw [integral_congr_ae (he x (Finset.mem_filter.mp hx).2)]; simp

theorem Rsub (L : ℕ) (A : Block) (h : Disjoint B U) :
    R L (U ∪ B) A = R L U A - w L A B := by
  rw [eq_sub_iff_add_eq,wsum]
  unfold R sites
  let S := (Auxiliary47.attachCandidates L A).filter (· ∉ U)
  have he : ((Auxiliary47.attachCandidates L A).filter (· ∉ U ∪ B)) = S.filter (· ∉ B) := by
    ext; simp [S,and_assoc]
  rw [he, ← Finset.sum_subset (s₁ := S.filter (· ∈ B)) (s₂ := B)
    (fun _ hx => (Finset.mem_filter.mp hx).2) (fun x hx hn => Auxiliary47.attachWeight_zero_of_notMem L A x
      (fun ha => hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,Finset.disjoint_left.mp h hx⟩,hx⟩)))]
  rw [add_comm,Finset.sum_filter_add_sum_filter_not]
theorem delete (L : ℕ) (b : ℝ≥0) (h : Disjoint X (U ∪ B)) (hd : Disjoint B U) :
    p L b (U ∪ B) X = p L b U X * Real.exp (b * w L X B) := by
  obtain rfl|⟨x,hx⟩ := X.eq_empty_or_nonempty
  · simp [p]
  simp only [p,shapeProb,mem_shape_event hx,w]
  rw [cluster_shape_probability_deletion L b hx h hd,neg_mul,Real.exp_neg]
  field_simp
theorem pair (L : ℕ) (b : ℝ≥0) (U A B X Y : Block) :
    q L b U A X * q L b (U ∪ X) B Y =
    q L b U B Y * q L b (U ∪ Y) A X := by
  by_cases h : Disjoint X U
  · by_cases hy : Disjoint Y (U ∪ X)
    · have ⟨hyu,hyx⟩ := Finset.disjoint_union_right.mp hy
      rw [q,q,q,q,delete L b hy h,delete L b (Finset.disjoint_union_right.mpr ⟨h,hyx.symm⟩) hyu,ws L X Y]
      ring
    by_cases h' : Disjoint Y U
    · have h'' : ¬Disjoint X (U ∪ Y) := fun g => hy
        (Finset.disjoint_union_right.mpr ⟨h',(Finset.disjoint_union_right.mp g).2.symm⟩)
      simp [q,p,shapeProb_eq_zero h'',shapeProb_eq_zero hy]
    simp [q,p,shapeProb_eq_zero h',shapeProb_eq_zero hy]
  have h' : ¬Disjoint X (U ∪ Y) := fun g => h (Finset.disjoint_union_right.mp g).1
  simp [q,p,shapeProb_eq_zero h,shapeProb_eq_zero h']

open Auxiliary77 (Shape)
private def single (x : Site) : Shape := ⟨{x},Finset.singleton_nonempty x⟩
private theorem J0 (L : ℕ) (b : ℝ≥0) (A : Shape) (x : Site) :
    Auxiliary831.J L 0 b A (single x) = if x ∈ A.1 then p L b ∅ A.1 else 0 := by
  rw [Auxiliary831.J,measureReal_def,Auxiliary120.coupling,Measure.prod_apply (Auxiliary831.event_meas ..),
    Auxiliary243.percolationMeasure_zero,lintegral_dirac,tsub_zero]
  have hc : cluster (fun _ => false) x = ({x} : Set Site) := by
    ext z; constructor
    · intro hz; change Relation.ReflTransGen _ _ _ at hz
      induction hz with
      | refl => rfl
      | tail _ he _ => obtain ⟨_,he⟩ := he; cases he
    · rintro (rfl : z = x); exact mem_cluster_self _ _
  have he : Prod.mk (fun _ : Bond => false) ⁻¹' Auxiliary831.event A (single x) =
      if x ∈ A.1 then Auxiliary150.atom ∅ A else ∅ := by
    ext ω
    have ha : (fun _ : Bond => false) ∈ Auxiliary150.atom ∅ (single x) := Auxiliary150.atom_empty_iff.mpr
      ⟨x,by simp [single],by simpa [single] using hc⟩
    simp only [mem_preimage,Auxiliary831.event,mem_ofPred_eq,
      single, Finset.singleton_subset_iff,Set.mem_ite_empty_right]
    tauto
  rw [he]; split <;> simp [p,shapeProb,Auxiliary150.atom]

def jump (B : Block) (d : Block × Block) : ℝ :=
  (if d.1 ∪ d.2 = B then 1 else 0) - (if d.1 = B then 1 else 0)
def j (L : ℕ) (b : ℝ≥0) (U A B : Block) (d : Block × Block) :=
  jump B d * q L b U A d.1 * q L b (U ∪ d.1) d.1 d.2
private theorem full (hb : (b : ℝ≥0∞) < criticalIntensity L) (A B : Block) (hn : B.Nonempty) :
    ∃ r, HasDerivWithinAt (fun x : ℝ => q L x.toNNReal ∅ A B) r (Ici 0) b ∧
      HasSum (j L b ∅ A B) r := by
  choose r hd hs using fun x => Auxiliary831.joint_lattice_deriv (show (0:ℝ≥0) ≤ b from bot_le) hb ⟨B,hn⟩ (single x)
  have h := HasDerivWithinAt.fun_sum (u := B) (fun x _ => (hd x).mul_const (attachWeight L A x))
  have he (a : ℝ≥0) : (∑ x ∈ B, Auxiliary831.J L 0 a ⟨B,hn⟩ (single x) * attachWeight L A x) =
      q L a ∅ A B := by
    rw [q,wsum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [J0,ite_eq_left hx]
  simp only [he,NNReal.coe_zero] at h
  refine ⟨_,h,?_⟩
  let e (z : Shape × Shape) : Block × Block := (z.1.1,z.2.1)
  have hi : Function.Injective e := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))
  apply (hi.hasSum_iff ?_).mp
  · refine (hasSum_sum (s := B) fun x _ => (hs x).mul_right (attachWeight L A x)).congr_fun ?_
    rintro ⟨X,Y⟩
    have hj : Auxiliary831.jump ⟨B,hn⟩ (X,Y) = jump B (X.1,Y.1) := by
      simp [Auxiliary831.jump,jump,Auxiliary831.dst,Auxiliary831.join,← Subtype.val_inj]
    simp only [Function.comp_apply, j,e, hj, J0,Finset.empty_union]
    by_cases hz : jump B (X.1,Y.1) = 0
    · simp [hz]
    have hx : X.1 ⊆ B := by
      by_cases hh : X.1 ∪ Y.1 = B
      · exact hh ▸ Finset.subset_union_left
      by_cases h : X.1 = B
      · exact h.subset
      simp [jump,hh,h] at hz
    rw [← Finset.sum_subset hx (by intro x _ hn; simp [hn])]
    simp only [q, wsum L A,Auxiliary831.W, Auxiliary831.rate, p, Finset.mul_sum,Finset.sum_mul]
    unfold w
    exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]; ring
  · rintro ⟨X,Y⟩ hn
    obtain rfl|hx := X.eq_empty_or_nonempty
    · simp [j,q,p]
    obtain rfl|hy := Y.eq_empty_or_nonempty
    · simp [j,q,p]
    exact (hn ⟨(⟨X,hx⟩,⟨Y,hy⟩),rfl⟩).elim
def loss (L : ℕ) (b : ℝ≥0) (U A B : Block) (d : Block × Block) :=
  if d.1 = B then q L b U A B * q L b (U ∪ B) B d.2 else 0
theorem losses (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block) :
    HasSum (loss L b U A B) (q L b U A B * R L (U ∪ B) B) := by
  have hi : Function.Injective (Prod.mk B : Block → Block × Block) := fun _ _ h => congrArg Prod.snd h
  rw [← hi.hasSum_iff (by rintro ⟨X,Y⟩ h; simp [loss,show X ≠ B from fun he => h ⟨Y,by simp [he]⟩])]
  simpa [Function.comp_def,loss] using (row hb (U ∪ B) B).mul_left (q L b U A B)
theorem gain (L : ℕ) (b : ℝ≥0) (U A B : Block) (d : Block × Block) :
    j L b U A B d + loss L b U A B d =
    if d.1 ∪ d.2 = B then q L b U A d.1 * q L b (U ∪ d.1) d.1 d.2 else 0 := by
  simp only [j,loss,jump]; split_ifs <;> simp_all
theorem grow (L : ℕ) (b : ℝ≥0) (A : Block) (hd : Disjoint B U) :
    q L b U A B = q L b ∅ A B * Real.exp (b * w L B U) := by
  have h := delete L b (U := ∅) (B := U) (X := B) (by simpa using hd) (Finset.disjoint_empty_right _)
  rw [Finset.empty_union] at h; rw [q,q,h];ring

theorem derivative (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block) :
    ∃ r, HasDerivWithinAt (fun x : ℝ => q L x.toNNReal U A B) r (Ici 0) b ∧
      HasSum (j L b U A B) r := by
  by_cases h : Disjoint B U ∧ B.Nonempty
  · obtain ⟨r,hd,hs⟩ := full hb A B h.2
    have he := hd.mul (((hasDerivAt_id' (b:ℝ)).mul_const (w L B U)).exp.hasDerivWithinAt)
    have eq (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : q L x.toNNReal U A B = q L x.toNNReal ∅ A B *
        Real.exp (x * w L B U) := by rw [grow L _ _ h.1,Real.coe_toNNReal _ hx]
    refine ⟨_,he.congr eq (eq _ b.coe_nonneg),?_⟩
    simp only [Real.toNNReal_coe,one_mul]
    have hg := ((hs.add (losses hb ∅ A B)).mul_right (Real.exp (b * w L B U))).sub (losses hb U A B)
    rw [Finset.empty_union,Finset.union_comm U B,Rsub L B h.1.symm,grow L b A h.1] at hg
    convert hg.congr_fun (g := j L b U A B) ?_ using 1
    · ring
    rintro ⟨X,Y⟩; rw [eq_sub_iff_add_eq]
    rw [gain,gain]; split
    · next hxy =>
      change X ∪ Y = B at hxy
      subst B
      obtain ⟨hx,hy⟩ := Finset.disjoint_union_left.mp h.1
      by_cases hd : Disjoint Y X
      · have ht := delete L b (Finset.disjoint_union_right.mpr ⟨hd,hy⟩) hx.symm
        rw [Finset.empty_union, grow L b A hx, Finset.union_comm U X,q, q, q, ht,
          ws L (X ∪ Y) U,ws L X U,ws L Y U,wsum L U (X ∪ Y),Finset.sum_union hd.symm, mul_add,Real.exp_add]
        simp only [wsum]; ring
      have hy' : ¬Disjoint Y (U ∪ X) := fun g => hd (Finset.disjoint_union_right.mp g).2
      simp [q,p,shapeProb_eq_zero hd,shapeProb_eq_zero hy']
    · ring
  have hz (a : ℝ≥0) : q L a U A B = 0 := by_contra fun hn => h (valid hn)
  refine ⟨0,by simp only [hz];exact hasDerivWithinAt_const ..,hasSum_zero.congr_fun ?_⟩
  rintro ⟨X,Y⟩
  have hj := gain L b U A B (X,Y)
  simp only [loss,hz,zero_mul,ite_self,add_zero] at hj
  rw [hj]; split
  · next he =>
    by_cases hx : q L b U A X = 0
    · simp [hx]
    by_cases hy : q L b (U ∪ X) X Y = 0
    · simp [hy]
    exact (h (he ▸ (show Disjoint (X ∪ Y) U ∧ (X ∪ Y).Nonempty from
      ⟨Finset.disjoint_union_left.mpr ⟨(valid hx).1,(Finset.disjoint_union_right.mp (valid hy).1).1⟩,
        (valid hx).2.mono Finset.subset_union_left⟩))).elim
  · rfl

def D (L : ℕ) (b : ℝ≥0) (U A X : Block) := ∑' d, j L b U A X d
theorem dQ (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A X : Block) :
    HasDerivWithinAt (fun x : ℝ => q L x.toNNReal U A X) (D L b U A X) (Ici 0) b := by
  obtain ⟨r,h,h'⟩ := derivative hb U A X; rwa [D,h'.tsum_eq]
def dq (L : ℕ) (b : ℝ≥0) (U A X Y : Block) := q L b U A Y - q L b (U ∪ X) A Y
theorem dpair (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B X Y : Block) :
    HasDerivWithinAt (fun x : ℝ => q L x.toNNReal U A X * dq L x.toNNReal U B X Y)
      (D L b U A X * dq L b U B X Y + D L b U B Y * dq L b U A Y X -
        q L b U A X * q L b (U ∪ X) B Y * w L X Y) (Ici 0) b := by
  have h := dQ hb U A X
  have hd := dQ hb U B Y
  by_cases hx : Disjoint X U
  · by_cases hy : Disjoint Y (U ∪ X)
    · obtain ⟨hyu,hyx⟩ := Finset.disjoint_union_right.mp hy
      have h₁ (a : ℝ≥0) : q L a (U ∪ X) B Y = q L a U B Y * Real.exp (a * w L X Y) := by
        rw [q,q,delete L a hy hx,ws L X Y]; ring
      have h₂ : q L b (U ∪ Y) A X = q L b U A X * Real.exp (b * w L X Y) := by
        rw [q,q,delete L b (Finset.disjoint_union_right.mpr ⟨hx,hyx.symm⟩) hyu];ring
      have hp := h.mul (hd.sub (hd.mul (((hasDerivAt_id' (b:ℝ)).mul_const (w L X Y)).exp.hasDerivWithinAt)))
      refine (hp.congr (fun x hx' => ?_) ?_).congr_deriv ?_
      · simp [dq,h₁,Real.coe_toNNReal _ (show 0 ≤ x from hx')]
      · simp [dq,h₁]
      · simp only [Real.toNNReal_coe,Pi.sub_apply,Pi.mul_apply,dq,h₁,h₂];ring
    by_cases hyu : Disjoint Y U
    · have hx' : ¬Disjoint X (U ∪ Y) := fun g => hy (Finset.disjoint_union_right.mpr
        ⟨hyu,(Finset.disjoint_union_right.mp g).2.symm⟩)
      simpa [dq,q,p,shapeProb_eq_zero hy,shapeProb_eq_zero hx',mul_comm] using h.fun_mul hd
    have hz : D L b U B Y = 0 := by
      apply UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici _ _ b.coe_nonneg) hd
      simp [q,p,shapeProb_eq_zero hyu]; exact hasDerivWithinAt_const ..
    simp [dq,q,p,shapeProb_eq_zero hyu,shapeProb_eq_zero hy,hz]; exact hasDerivWithinAt_const ..
  have hz : D L b U A X = 0 := by
    apply UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici _ _ b.coe_nonneg) h
    simp [q,p,shapeProb_eq_zero hx]; exact hasDerivWithinAt_const ..
  have hx' : ¬Disjoint X (U ∪ Y) := fun g => hx (Finset.disjoint_union_right.mp g).1
  simp [dq,q,p,shapeProb_eq_zero hx,shapeProb_eq_zero hx',hz]; exact hasDerivWithinAt_const ..

abbrev Test := Block → ℂ
def clip (s : Finset Block) (f : Test) (B : Block) := if B ∈ s then f B else 0
def inc (L : ℕ) (b : ℝ≥0) (U B : Block) (g : Test) (X : Block) :=
  T L b U B g - T L b (U ∪ X) B g
def test (L : ℕ) (b : ℝ≥0) (U B : Block) (f g : Test) (X : Block) := f X * inc L b U B g X
def F (L : ℕ) (b : ℝ≥0) (U A B : Block) (f g : Test) := T L b U A (test L b U B f g)
def gen (L : ℕ) (b : ℝ≥0) (U A : Block) (f : Test) :=
  T L b U A fun X => T L b (U ∪ X) X fun Y => f (X ∪ Y) - f X
def cyc (L : ℕ) (b : ℝ≥0) (U A B : Block) (f g : Test) :=
  T L b U A fun X => f X * T L b (U ∪ X) B (fun Y => (w L X Y : ℂ) * g Y)
theorem trunc (L : ℕ) (b : ℝ≥0) (U A : Block) (s : Finset Block) (f : Test) :
    T L b U A (clip s f) = ∑ X ∈ s, (q L b U A X : ℂ) * f X := by
  rw [T,tsum_eq_sum (s := s) (by intro X hx; simp [clip,hx])]
  exact Finset.sum_congr rfl fun X hx => by rw [clip,ite_eq_left hx]
theorem gtrunc (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A : Block) (s : Finset Block) (f : Test) :
    gen L b U A (clip s f) = ∑ B ∈ s, (D L b U A B : ℂ) * f B := by
  have hs B : HasSum (j L b U A B) (D L b U A B) := (derivative hb U A B).choose_spec.2.summable.hasSum
  let H (z : Block × Block) := (q L b U A z.1 : ℂ) * ((q L b (U ∪ z.1) z.1 z.2 : ℂ) *
    (clip s f (z.1 ∪ z.2) - clip s f z.1))
  have h : HasSum H (∑ B ∈ s, (D L b U A B : ℂ) * f B) := by
    refine (hasSum_sum (s := s) fun B _ => (Complex.ofRealCLM.hasSum (hs B)).mul_right (f B)).congr_fun ?_
    rintro ⟨X,Y⟩
    simp only [H,Complex.ofRealCLM_apply,j,jump,Complex.ofReal_mul,Complex.ofReal_sub,
      apply_ite Complex.ofReal,Complex.ofReal_zero,sub_mul,ite_mul,one_mul,
      zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,clip]
    split_ifs <;> ring
  rw [← h.tsum_eq,h.summable.tsum_prod]
  simp only [gen,T,H,tsum_mul_left]

def dF (L : ℕ) (b : ℝ≥0) (U A B : Block) (f g : Test) :=
  gen L b U A (test L b U B f g) + gen L b U B (test L b U A g f) - cyc L b U A B f g
theorem clipT (L : ℕ) (b : ℝ≥0) (U A : Block) (s : Finset Block) (f g : Test) :
    T L b U A (fun X => clip s f X * g X) = ∑ X ∈ s, (q L b U A X : ℂ) * (f X * g X) := by
  rw [← trunc L b U A s (fun X => f X * g X)]
  simp [clip,ite_mul]; rfl
theorem cliptest (L : ℕ) (b : ℝ≥0) (U B : Block) (s : Finset Block) (f g : Test) :
    test L b U B (clip s f) (clip s g) =
      clip s (fun X => f X * ∑ Y ∈ s, (dq L b U B X Y : ℂ) * g Y) := by
  funext X; simp [test,inc,trunc,dq,clip,ite_mul,sub_mul,Finset.sum_sub_distrib]
theorem ftrunc (L : ℕ) (b : ℝ≥0) (U A B : Block) (s : Finset Block) (f g : Test) :
    F L b U A B (clip s f) (clip s g) = ∑ X ∈ s, ∑ Y ∈ s,
      ((q L b U A X * dq L b U B X Y : ℝ) : ℂ) * (f X * g Y) := by
  rw [F,cliptest,trunc];simp only [Finset.mul_sum,Complex.ofReal_mul];congr 1
  funext X; exact Finset.sum_congr rfl fun Y _ => by ring
theorem finiteD (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block) (s : Finset Block) (f g : Test) :
    HasDerivWithinAt (fun x : ℝ => F L x.toNNReal U A B (clip s f) (clip s g))
      (dF L b U A B (clip s f) (clip s g)) (Ici 0) b := by
  simp_rw [ftrunc]
  refine (HasDerivWithinAt.fun_sum (u := s) (fun X _ => HasDerivWithinAt.fun_sum
    (u := s) (fun Y _ => (dpair hb U A B X Y).ofReal_comp.mul_const (f X * g Y)))).congr_deriv ?_
  rw [dF,cliptest,cliptest,gtrunc hb,gtrunc hb,cyc,clipT]
  have h (X) : T L b (U ∪ X) B (fun Y => (w L X Y : ℂ) * clip s g Y) =
      ∑ Y ∈ s, (q L b (U ∪ X) B Y : ℂ) * (g Y * w L X Y) := by
    simp_rw [mul_comm (w L X _ : ℂ)];exact clipT .. 
  simp only [h,Finset.mul_sum]
  conv_rhs => lhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_sub]
  exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by ring

def Small (f : Test) := ∀ X, ‖f X‖ ≤ sz X
theorem vs (k : Space) : Small (fourierVolume k) := by
  intro X; rw [fourierVolume]
  exact (norm_sum_le _ _).trans (by simp [sz,F16.latticePhase,Complex.norm_exp_I_mul_ofReal])
theorem Small.cut {f : Test} (hf : Small f) (s : Finset Block) : Small (clip s f) := by
  intro X; rw [clip];split;exact hf _; simp [sz]
theorem wl (hL : 1 ≤ L) (X Y : Block) : ‖(w L X Y : ℂ)‖ ≤ sz X := by
  rw [w,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (Auxiliary547.merge_le hL X Y)).trans_eq (by simp [sz])
variable {f g : Test}
theorem smallT (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U A : Block) (hf : Small f) : ‖T L b U A f‖ ≤ sz A * M L t 1 := by
  simpa using (series hL ht hbt U A (f := f) (k := 1) zero_le_one (by simpa using (show ∀ X, _ from hf))).2
theorem inc_b (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U B X : Block) (hg : Small g) : ‖inc L b U B g X‖ ≤ 2 * (sz B * M L t 1) :=
  (norm_sub_le ..).trans (by rw [two_mul];exact add_le_add (smallT hL ht hbt _ _ hg) (smallT hL ht hbt _ _ hg))
theorem test_b (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U B : Block) (hf : Small f) (hg : Small g) (X : Block) :
    ‖test L b U B f g X‖ ≤ 2 * (sz B * M L t 1) * sz X ^ 1 := by
  rw [test,norm_mul,pow_one,mul_comm]
  exact mul_le_mul (inc_b hL ht hbt U B X hg) (hf X) (norm_nonneg _) (by have := mp L t 1;unfold sz;positivity)
def inside (L : ℕ) (b : ℝ≥0) (U : Block) (f : Test) (X : Block) :=
  T L b (U ∪ X) X fun Y => f (X ∪ Y) - f X
theorem diff_b {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 1)
    (X Y : Block) : ‖f (X ∪ Y) - f X‖ ≤ C * (2 * sz X + 1) * sz Y ^ 1 := by
  obtain rfl|hy := Y.eq_empty_or_nonempty
  · simp [sz]
  have h := (norm_sub_le (f (X ∪ Y)) (f X)).trans (add_le_add (hf _) (hf _))
  simp only [pow_one] at h ⊢
  refine h.trans ?_
  rw [← mul_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have h1 : (1:ℝ) ≤ sz Y := by exact_mod_cast hy.card_pos
  have h2 : sz (X ∪ Y) ≤ sz X + sz Y := by unfold sz;exact_mod_cast Finset.card_union_le X Y
  nlinarith [show 0 ≤ sz X from Nat.cast_nonneg _]
theorem inside_b (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U : Block) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 1) (X : Block) :
    ‖inside L b U f X‖ ≤ 3 * C * M L t 1 * sz X ^ 2 := by
  refine (series hL ht hbt (U ∪ X) X (by unfold sz; positivity) (diff_b hc hf X)).2.trans ?_
  have hs : sz X ≤ sz X ^ 2 := by unfold sz;exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) X.card
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hc (mp L t 1))]
def lastRow (L : ℕ) (b : ℝ≥0) (U B : Block) (f g : Test) (X : Block) :=
  f X * T L b (U ∪ X) B (fun Y => (w L X Y : ℂ) * g Y)
theorem wb (hL : 1 ≤ L) (hg : Small g) (X Y : Block) :
    ‖(w L X Y : ℂ) * g Y‖ ≤ sz X * sz Y ^ 1 := by
  rw [norm_mul,pow_one]; exact mul_le_mul (wl hL X Y) (hg Y) (norm_nonneg _) (Nat.cast_nonneg _)
theorem last_b (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U B : Block) (hf : Small f) (hg : Small g) (X : Block) :
    ‖lastRow L b U B f g X‖ ≤ sz B * M L t 1 * sz X ^ 2 := by
  rw [lastRow,norm_mul]
  exact (mul_le_mul (hf X) (series hL ht hbt (U ∪ X) B (Nat.cast_nonneg _) (wb hL hg X)).2
    (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
theorem dF_b (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U A B : Block) (hf : Small f) (hg : Small g) :
    ‖dF L b U A B f g‖ ≤ (12 * M L t 1 + 1) * M L t 1 * M L t 2 * sz A * sz B := by
  have hm := mp L t 1
  have h (A B : Block) {f g : Test} (hf : Small f) (hg : Small g) :=
    (series hL ht hbt U A (by unfold sz; positivity)
      (inside_b hL ht hbt U (by unfold sz; positivity) (test_b hL ht hbt U B hf hg))).2
  exact (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add (h A B hf hg) (h B A hg hf)))
    (series hL ht hbt U A (by unfold sz; positivity) (last_b hL ht hbt U B hf hg)).2).trans_eq (by ring))

section
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0} {s : ι → Finset Block}
  (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
  (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t) (hs : Tendsto s l atTop)
omit [l.IsCountablyGenerated] in
include hs in
theorem cl (f : Test) (X : Block) : Tendsto (fun i => clip (s i) f X) l (𝓝 (f X)) :=
  tendsto_const_nhds.congr' (by filter_upwards [hs.eventually (eventually_ge_atTop {X})]
                                with i hi using (ite_eq_left (hi (Finset.mem_singleton_self X))).symm)
include ht hbt hv hvt hs in
theorem vt (U A : Block) (hf : Small f) :
    Tendsto (fun i => T L (v i) U A (clip (s i) f)) l (𝓝 (T L b U A f)) :=
  vary ht hbt hv hvt U A (k := 1) zero_le_one
    (Eventually.of_forall fun i X => by simpa using hf.cut (s i) X)
    (fun X => by simpa using hf X) (cl hs _)
include ht hbt hv hvt hs in
theorem vtest (U B : Block) (_hf : Small f) (hg : Small g) (X : Block) :
    Tendsto (fun i => test L (v i) U B (clip (s i) f) (clip (s i) g) X) l
      (𝓝 (test L b U B f g X)) :=
  (cl hs f X).mul ((vt ht hbt hv hvt hs U B hg).sub (vt ht hbt hv hvt hs (U ∪ X) B hg))
include hL ht hbt hv hvt hs in
theorem vgen (U A B : Block) (hf : Small f) (hg : Small g) :
    Tendsto (fun i => gen L (v i) U A (test L (v i) U B (clip (s i) f) (clip (s i) g))) l
      (𝓝 (gen L b U A (test L b U B f g))) := by
  have hm := mp L t 1
  have hp : 0 ≤ 2 * (sz B * M L t 1) := by unfold sz;positivity
  have hi := hvt.mono fun i hi => test_b hL ht hi U B (hf.cut (s i)) (hg.cut (s i))
  have he := test_b hL ht hbt U B hf hg
  refine vary ht hbt hv hvt U A (by positivity)
    (by filter_upwards [hi,hvt] with i hh hi using inside_b hL ht hi U hp hh)
    (inside_b hL ht hbt U hp he) ?_
  intro X
  exact vary ht hbt hv hvt (U ∪ X) X (by unfold sz;positivity)
    (hi.mono fun i hh => diff_b hp hh X) (diff_b hp he X)
    (fun Y => (vtest ht hbt hv hvt hs U B hf hg (X ∪ Y)).sub (vtest ht hbt hv hvt hs U B hf hg X))
include hL ht hbt hv hvt hs in
theorem vdF (U A B : Block) (hf : Small f) (hg : Small g) :
    Tendsto (fun i => dF L (v i) U A B (clip (s i) f) (clip (s i) g)) l (𝓝 (dF L b U A B f g)) := by
  refine ((vgen hL ht hbt hv hvt hs U A B hf hg).add (vgen hL ht hbt hv hvt hs U B A hg hf)).sub ?_
  exact vary ht hbt hv hvt U A (mul_nonneg (Nat.cast_nonneg _) (mp ..))
    (hvt.mono fun i hi => last_b hL ht hi U B (hf.cut (s i)) (hg.cut (s i))) (last_b hL ht hbt U B hf hg)
    fun X => (cl hs f X).mul (vary ht hbt hv hvt (U ∪ X) B (Nat.cast_nonneg _)
      (Eventually.of_forall fun i => wb hL (hg.cut (s i)) X) (wb hL hg X) fun Y => (cl hs g Y).const_mul _)
end
theorem vf (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hf : Small f) (hg : Small g) :
    Tendsto (fun s => F L b U A B (clip s f) (clip s g)) atTop (𝓝 (F L b U A B f g)) := by
  have hm := mp L b 1
  exact vary hb le_rfl (v := fun _ => b) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    U A (by unfold sz;positivity) (Eventually.of_forall fun i => test_b hL hb le_rfl U B (hf.cut i) (hg.cut i))
    (test_b hL hb le_rfl U B hf hg) (vtest hb le_rfl tendsto_const_nhds
      (Eventually.of_forall fun _ => le_rfl) tendsto_id U B hf hg)
theorem deriveF (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hf : Small f) (hg : Small g) :
    HasDerivWithinAt (fun x : ℝ => F L x.toNNReal U A B f g) (dF L b U A B f g) (Ici 0) b := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have ht' : (b : ℝ) < t := by exact_mod_cast hbt
  let S := Ici (0:ℝ) ∩ Iio (t : ℝ)
  have he (x) (hx : x ∈ S) := subcrit (show x.toNNReal ≤ t by simpa using Real.toNNReal_le_toNNReal (show x < (t:ℝ) from hx.2).le) ht
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := S) ?_
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')))
  refine Auxiliary836.derivative_limit (l := atTop) S ((convex_Ici _).inter (convex_Iio _)) _ ⟨b.coe_nonneg,ht'⟩
    (fun s x => F L x.toNNReal U A B (clip s f) (clip s g)) (fun s x => dF L x.toNNReal U A B (clip s f) (clip s g))
    _ _ ?_ (fun x hx => vf hL (he x hx) U A B hf hg) ?_
  · intro s x hx; have h := finiteD (he x hx) U A B s f g
    rw [Real.coe_toNNReal x hx.1] at h;exact h.mono inter_subset_left
  · have hv : Tendsto (fun i : Finset Block × ℝ => i.2.toNNReal) (atTop ×ˢ 𝓝[S] (b:ℝ)) (𝓝 b) := by
      simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto (b:ℝ)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have h : b < t := by exact_mod_cast hbt
    exact vdF hL ht h.le hv ((hv.eventually (gt_mem_nhds h)).mono fun _ h => h.le) tendsto_fst U A B hf hg

theorem flipF (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hf : Small f) (hg : Small g) : F L b U A B f g = F L b U B A g f := by
  refine tendsto_nhds_unique (vf hL hb U A B hf hg)
    ((vf hL hb U B A hg hf).congr (fun s => ?_))
  rw [ftrunc,ftrunc,Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  simp only [dq,mul_sub,pair L b U B A Y X,mul_comm (q L b U B Y) (q L b U A X),mul_comm (g Y)]
def unitTest (X : Block) : ℂ := if X.Nonempty then 1 else 0
theorem smallOne : Small unitTest := by
  intro X; unfold unitTest; split
  · next h => rw [norm_one];exact_mod_cast h.card_pos
  simp [sz]
theorem Tunit (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A : Block) :
    T L b U A unitTest = (R L U A : ℂ) := by
  refine (HasSum.congr_fun (Complex.ofRealCLM.hasSum (row hb U A)) ?_).tsum_eq
  intro X; by_cases h : q L b U A X = 0
  · simp [h]
  simp [unitTest,(valid h).2]
theorem first (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hg : Small g) : F L b U A B unitTest g = T L b U B (fun Y => (w L A Y : ℂ) * g Y) := by
  rw [flipF hL hb U A B smallOne hg]
  refine tsum_congr fun Y => ?_
  by_cases h : q L b U B Y = 0
  · simp [h]
  simp [test,inc,Tunit hb,Rsub L A (valid h).1,mul_comm]
theorem inside_eq (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U B X : Block)
    (hf : Small f) (hg : Small g) (ha : ∀ X Y, Disjoint X Y → f (X ∪ Y) = f X + f Y) :
    inside L b U (test L b U B f g) X =
      F L b (U ∪ X) X B f g + T L b (U ∪ X) X f * inc L b U B g X + lastRow L b U B f g X := by
  have hm := mp L b 1
  have hs (a : Test) (h : Small a) := (series hL hb le_rfl (U ∪ X) X (by unfold sz; positivity)
    (test_b hL hb le_rfl (U ∪ X) B h hg)).1
  have h' := (series hL hb le_rfl (U ∪ X) X (f := f) (k := 1) zero_le_one
    (fun Y => by simpa using hf Y)).1
  rw [lastRow,← first hL hb _ _ _ hg]
  refine (HasSum.congr_fun (((hs f hf).add (h'.mul_right (inc L b U B g X))).add
    ((hs _ smallOne).mul_left (f X))) ?_).tsum_eq
  intro Y
  by_cases h : q L b (U ∪ X) X Y = 0
  · simp [h]
  simp only [test,ha X Y (Finset.disjoint_union_right.mp (valid h).1).2.symm,unitTest,
    ite_eq_left (valid h).2,inc,Finset.union_assoc];ring

theorem om (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Block) (x : Site) : offMoment L b U 1 x < ⊤ := by
  by_cases hx : x ∈ U
  · simp [offMoment,clusterOff_of_mem hx]
  exact (Auxiliary49.offMoment_le_volumeMoment L b U 1 x hx).trans_lt (volumeMoment_lt_top hb _)
theorem tmean (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A : Block) (k : Space) :
    T L b U A (fourierVolume k) = ∑ x ∈ Auxiliary47.attachCandidates L A, (attachWeight L A x : ℂ) *
      ∫ ω, finLift (fourierVolume k) (clusterOff U ω x) ∂percolationMeasure L b := by
  rw [siteT hb U A _ (fun x _ => (Auxiliary543.site_mean (om hb U x) k).1)]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro x hx hn; have h : x ∈ U := by simpa [sites,hx] using hn
  simp [clusterOff_of_mem h,finLift,fourierVolume]
abbrev del (L : ℕ) (b : ℝ≥0) (U : Block) (k : Space) (v : Site) (X : Block) :=
  phasedDeletionIncrement L b U X v k
theorem delEq (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Block) (k : Space) (v : Site) (X : Block) :
    del L b U k v X = (∫ ω, finLift (fourierVolume k) (clusterOff U ω v) ∂percolationMeasure L b) -
      ∫ ω, finLift (fourierVolume k) (clusterOff (U ∪ X) ω v) ∂percolationMeasure L b := by
  simp only [del,phasedDeletionIncrement,Complex.ofReal_sub,mul_sub]
  exact ((Auxiliary543.site_mean (om hb U v) k).2.sub (Auxiliary543.site_mean (om hb (U ∪ X) v) k).2).tsum_eq
theorem delZero (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space) {v : Site} (hv : v ∈ U) (X : Block) :
    del L b U k v X = 0 := by
  rw [delEq hb]; simp [clusterOff_of_mem hv,clusterOff_of_mem (Finset.mem_union_left X hv)]
theorem incEq (hb : (b : ℝ≥0∞) < criticalIntensity L) (U B : Block) (k : Space) (X : Block) :
    inc L b U B (fourierVolume k) X =
      ∑ v ∈ sites L U B, (attachWeight L B v : ℂ) * del L b U k v X := by
  simp only [inc,tmean hb,← Finset.sum_sub_distrib,← mul_sub,← delEq hb]
  symm; apply Finset.sum_subset (Finset.filter_subset ..)
  intro v hv hn; simp [delZero hb k (show v ∈ U by simpa [sites,hv] using hn)]
def I (L : ℕ) (b : ℝ≥0) (U : Block) (k : Space) (f : Test) (u v : Site) ω :=
  finLift (fun X => f X * del L b U k v X) (clusterOff U ω u)
theorem intI (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Block) (k : Space)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 1) (u v : Site) :
    Integrable (I L b U k f u v) (percolationMeasure L b) := by
  have h (S : Block) : ‖∫ ω, finLift (fourierVolume k) (clusterOff S ω v) ∂percolationMeasure L b‖ ≤ M L b 1 := by
    rw [← (moment hb v 1).2]
    apply norm_integral_le_of_norm_le (moment hb v 1).1
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    simpa only [one_mul] using lift_le zero_le_one (k := 1) (f := fourierVolume k)
      (fun X => by simpa using vs k X) (le_refl ω) S v (hw v)
  refine lint hb (mul_nonneg (add_nonneg (mp L b 1) (mp L b 1)) hc) (k := 1) (fun X => ?_) U u
  rw [norm_mul,mul_comm,delEq hb,mul_assoc]
  exact mul_le_mul ((norm_sub_le ..).trans (add_le_add (h _) (h _))) (hf X) (norm_nonneg _) (add_nonneg (mp ..) (mp ..))
theorem expose (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block) (k : Space)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 1) :
    F L b U A B f (fourierVolume k) = ∑ u ∈ sites L U A, ∑ v ∈ sites L U B,
      ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) * ∫ ω, I L b U k f u v ω ∂percolationMeasure L b := by
  have he u : (fun ω => finLift (test L b U B f (fourierVolume k)) (clusterOff U ω u)) =
      fun ω => ∑ v ∈ sites L U B, (attachWeight L B v : ℂ) * I L b U k f u v ω := by
    funext ω; unfold I finLift; split <;> simp [test,incEq hb,Finset.mul_sum,mul_left_comm]
  have hi u v (_ : v ∈ sites L U B) := (intI hb U k hc hf u v).const_mul (attachWeight L B v : ℂ)
  rw [F,siteT hb U A _ (by intro u _; rw [he]; exact integrable_finsetSum _ (hi u))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [he,integral_finsetSum _ (hi u)]
  simp [integral_const_mul,Finset.mul_sum,mul_assoc]

def remTest (L : ℕ) (b : ℝ≥0) (U : Block) (c : ℂ) (f : Test) (X : Block) :=
  T L b (U ∪ X) X f - c * f X
theorem rem_b (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (c : ℂ) (hf : Small f) (X : Block) :
    ‖remTest L b U c f X‖ ≤ (M L b 1 + ‖c‖) * sz X ^ 1 := by
  rw [pow_one,add_mul,mul_comm (M ..)]
  exact (norm_sub_le ..).trans (add_le_add (smallT hL hb le_rfl _ _ hf)
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)))
theorem Fb (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hf : Small f) (hg : Small g) :
    ‖F L b U A B f g‖ ≤ 2 * (sz B * M L b 1) * (sz A * M L b 1) :=
  (series hL hb le_rfl U A (by have := mp L b 1; unfold sz; positivity) (test_b hL hb le_rfl U B hf hg)).2
theorem splitGen (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (c : ℂ) (hf : Small f) (hg : Small g) (ha : ∀ X Y, Disjoint X Y → f (X ∪ Y) = f X + f Y) :
    gen L b U A (test L b U B f g) =
    T L b U A (fun X => F L b (U ∪ X) X B f g) + c * F L b U A B f g +
      F L b U A B (remTest L b U c f) g + cyc L b U A B f g := by
  have hm := mp L b 1
  have h₁ := (series hL hb le_rfl U A (C := 2 * (sz B * M L b 1) * M L b 1) (k := 1)
    (f := fun X => F L b (U ∪ X) X B f g) (by unfold sz;positivity)
    (fun X => (Fb hL hb _ _ _ hf hg).trans_eq (by ring))).1
  have h₂ := (series hL hb le_rfl U A (by unfold sz; positivity) (test_b hL hb le_rfl U B hf hg)).1
  have h₃ := (series hL hb le_rfl U A (C := (M L b 1 + ‖c‖) * (2 * (sz B * M L b 1))) (k := 1)
    (f := test L b U B (remTest L b U c f) g) (by unfold sz;positivity) (fun X => by
      rw [test,norm_mul]
      exact (mul_le_mul (rem_b hL hb U c hf X) (inc_b hL hb le_rfl U B X hg)
        (norm_nonneg _) (by unfold sz; positivity)).trans_eq (by ring))).1
  have h₄ := (series hL hb le_rfl U A (by unfold sz; positivity) (last_b hL hb le_rfl U B hf hg)).1
  refine (HasSum.congr_fun (((h₁.add (h₂.mul_left c)).add h₃).add h₄)
    (g := fun X => (q L b U A X : ℂ) * inside L b U (test L b U B f g) X) ?_).tsum_eq
  intro X; rw [inside_eq hL hb U B X hf hg ha,test,test,remTest];ring

end
end Auxiliary545
end Z6
