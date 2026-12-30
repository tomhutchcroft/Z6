module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MinimalCycleGraphMassesAux
import all Z6.Proofs.MinimalCycleGraphMassesAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TwoSeededCycleSwitchingAux
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import all Z6.Proofs.PivotalShortStretchBoundAux
import all Z6.Proofs.AttachmentRowMarginalAndLossBounds
import Z6.Proofs.ClockCutTestsPassToLatticeAux2
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import all Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Assembly.ChiDerivLeChiSq
import Z6.Assembly.AttachmentNormalization
import Z6.Defs.Sec5
import all Z6.Proofs.RankOnePathDeficitLossIdentities
/-! # Minimal loop cores -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2974.MinimalCycleGraphMasses
open Finset Equiv Equiv.Perm
variable {v s L : ℕ} {β : ℝ≥0}
open Auxiliary574
noncomputable section
open Z6.Auxiliary2974.MinimalCycleGraphMasses.Core
private def ev (A B : Shape) : Set Cfg := {ω | cluster ω 0 = A ∧ (B : SetS) ∈ clusters ω ∧ (B : SetS) ≠ A}
private def piece (L m : ℕ) (A B : Shape) : Cfg → ℝ≥0∞ := (ev A B).indicator (fun ω => base L m ω A B / (A.card : ℝ≥0∞))
private theorem pm (L m : ℕ) (A B : Shape) : Measurable (piece L m A B) := by
  refine Measurable.indicator (Measurable.div_const ?_ _)
    ((measurableSet_cluster_eq _ _).inter ((Auxiliary574.clusterEvent_meas _).inter (MeasurableSet.const _)))
  refine Measurable.tsum fun w => Measurable.tsum fun x => Measurable.tsum fun y =>
    measurable_const.mul (Measurable.pow_const ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
      (measurable_ncard.comp ?_)) _)
  exact Measurable.of_mem fun e => measurableSet_setOfPred.mp
    ((Auxiliary1016.measurableSet_mem_pivotalBonds_at _ _ e).inter (Auxiliary1016.measurableSet_mem_pivotalBonds_at _ _ e))
private theorem parts_eq {m : ℕ} (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Cfg → SetS → SetS → ℝ≥0∞) (G : Shape → Shape → Cfg → ℝ≥0∞)
    (hm : ∀ A B, Measurable (G A B)) (he : ∀ A B ω, ω ∈ ev A B → F ω A B = G A B ω) : total L β m F = ∑' q : Shape × Shape,
      ∫⁻ ω, piece L m q.1 q.2 ω * G q.1 q.2 ω ∂percolationMeasure L β := by
  rw [← lintegral_tsum (f := fun (q : Shape × Shape) ω => piece L m q.1 q.2 ω * G q.1 q.2 ω) (fun q => ((pm L m q.1 q.2).mul (hm _ _)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  let S := {q : Shape × Shape | ω ∈ ev q.1 q.2}; let f : S → {B : SetS // B ∈ clusters ω ∧ B ≠ cluster ω 0} := fun q => ⟨q.val.2,q.2.2.1,by rw [q.2.1]; exact q.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h; exact Subtype.ext (Prod.ext (coe_injective (a.2.1.symm.trans b.2.1))
        (coe_injective (congrArg Subtype.val h)))
    · rintro ⟨_,⟨x,rfl⟩,hn⟩
      exact ⟨⟨((hw 0).toFinset,(hw x).toFinset),by simp [S,ev,hn]; exact ⟨x,rfl⟩⟩, Subtype.ext (hw x).coe_toFinset⟩
  let W (q : Shape × Shape) := base L m ω q.1 q.2 / (q.1.card : ℝ≥0∞) * G q.1 q.2 ω; refine Eq.trans (b := ∑' q : S, W q.val) ?_ ?_
  · simp only [div_eq_mul_inv,← ENNReal.tsum_mul_right]
    rw [← (Equiv.ofBijective f hf).tsum_eq]; refine tsum_congr fun q => ?_
    simp only [ofBijective_apply,f,W,q.2.1,he _ _ _ q.2,Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,div_eq_mul_inv]; ring
  rw [_root_.tsum_subtype S W]; refine tsum_congr fun q => ?_
  simp [piece,W,S,Set.indicator_apply,ite_mul]
private def extRow (L : ℕ) (A U : Shape) (ω : Cfg) := ∑' x : {x : Site // x ∉ U}, mergeRate L A (cluster (closeAt U ω) x) ^ 2
private theorem ext_meas (L : ℕ) (A U : Shape) : Measurable (extRow L A U) := Measurable.tsum fun x => ((Auxiliary2966.mergeRate_measurable L A).comp
    (measurable_clusterOff U x)).pow_const _
private theorem outside (L : ℕ) (A B : Shape) (ω : Cfg) (h : ω ∈ ev A B) : tail L 2 ω A B = extRow L A (A ∪ B) ω := by
  have hh (x : Site) : x ∉ A ∪ B ↔ cluster ω x ≠ A ∧ cluster ω x ≠ B := by
    have e (C : Shape) (hc : (C : SetS) ∈ clusters ω) : x ∈ C ↔ cluster ω x = C := ⟨Auxiliary1017.cl_at hc,fun he => by rw [← mem_coe,← he]; exact mem_cluster_self _ _⟩
    rw [mem_union,e A ⟨_,h.1⟩,e B h.2.1,not_or]
  have eq (x) (hx : x ∉ A ∪ B) : cluster (closeAt (A ∪ B) ω) x = cluster ω x := by
    rw [Auxiliary108.cluster_union_of_disjoint,Auxiliary45.cluster_closeAt_eq_of_root_cluster_eq ω A h.1
      (fun e => hx (mem_union_left _ e))]
    intro z hz hz'; exact ((hh _).mp hx).2 ((cluster_eq_of_mem (cluster_mono (Auxiliary13.closeAt_le _ _) _ hz)).symm.trans
      (Auxiliary1017.cl_at h.2.1 hz'))
  have he : clustersOff (A ∪ B) ω = {C : SetS | C ∈ clusters ω ∧ C ≠ A ∧ C ≠ B} := by
    ext C; constructor
    · rintro ⟨x,hx,rfl⟩
      rw [Set.mem_ofPred_eq,eq x hx]; exact ⟨⟨_,rfl⟩,(hh x).mp hx⟩
    rintro ⟨⟨x,rfl⟩,hx⟩; exact ⟨x,(hh x).mpr hx,(eq x ((hh x).mpr hx)).symm⟩
  rw [extRow,Auxiliary57.tsum_exterior_cluster_partition _ _ (fun C => mergeRate L A C ^ 2),he]; simp only [tail,extra,ite_true]; rfl
open ProbabilityTheory
-- The pivotal test on the first lobe is determined by bonds meeting A or B.
-- The second lobe uses the complement, which lets us restore its deleted domain.
private theorem independent (L m : ℕ) (β : ℝ≥0) (A B : Shape) : IndepFun (piece L m A B) (extRow L A (A ∪ B)) (percolationMeasure L β) := by
  let S := {e : Bond | ∃ a ∈ A ∪ B, a ∈ e.1}; have step (ω η : Cfg) (h : ∀ e ∈ S, ω e = η e) (hω : ω ∈ ev A B) : η ∈ ev A B ∧ piece L m A B ω = piece L m A B η := by
    have hB : ∀ e : Bond, (∃ a ∈ B, a ∈ e.1) → ω e = η e := fun e ⟨x,hx,he⟩ => h e ⟨x,mem_union_right _ hx,he⟩
    obtain ⟨x,hx⟩ := hω.2.1; have hη : η ∈ ev A B := ⟨Auxiliary574.touch_cluster_eq hω.1
      (fun e ⟨z,hz,he⟩ => h e ⟨z,mem_union_left _ hz,he⟩), ⟨x,Auxiliary574.touch_cluster_eq hx hB⟩,hω.2.2⟩
    refine ⟨hη,?_⟩
    rw [piece,Set.indicator_of_mem hω,Set.indicator_of_mem hη]; congr 1
    refine tsum_congr fun w => tsum_congr fun u => tsum_congr fun y => ?_
    have hp (z : Site) := Auxiliary108.pivotal_eq_of_agree (v := z)
      (Auxiliary1017.cl_at hω.2.1 (y 0).2) (Auxiliary1017.cl_at hη.2.1 (y 0).2) hB
    simp only [count,armSet,hp]
  rw [IndepFun_iff]; rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  apply Auxiliary218.indep_percolation L β (S := S) disjoint_compl_right (pm L m A B hs) (ext_meas L A _ ht)
  · intro ω η h
    suffices piece L m A B ω = piece L m A B η by simp [this]
    by_cases ho : ω ∈ ev A B
    · exact (step ω η h ho).2
    have he : η ∉ ev A B := fun he => ho (step η ω (fun e h' => (h e h').symm) he).1; simp [piece,ho,he]
  · intro ω η h
    have he : closeAt (A ∪ B) ω = closeAt (A ∪ B) η := by
      funext e; unfold closeAt; split
      · rfl
      next hh => exact h _ hh
    simp [extRow,he]
@[expose] def arm (L : ℕ) (β : ℝ≥0) (A : Shape) : ℝ≥0∞ := (∫⁻ ω, ∑' C : clustersOff A ω, ((C : SetS).encard : ℝ≥0∞) *
    mergeRate L A C * normalizedRate L β A C ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card)
@[expose] def test (L : ℕ) (β : ℝ≥0) (d : ℕ) (A B : SetS) := if d = 2 then finLift (arm L β) A else normalizedRate L β A B ^ d
@[expose] def pay (L : ℕ) (β : ℝ≥0) (d : ℕ) (A B : SetS) := (A.encard : ℝ≥0∞) * (ENNReal.ofReal (flowG L β * chiReal L β) ^ d * test L β d A B)
private theorem cost (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (A B : Shape) : (∫⁻ ω, extRow L A (A ∪ B) ω ∂percolationMeasure L β) ≤ pay L β 2 A B := by
  have hz := mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L))
  have hv : A ⊆ A ∪ B := subset_union_left; refine le_trans (b := ∫⁻ ω, extRow L A A ω ∂percolationMeasure L β) ?_ ?_
  · refine lintegral_mono fun ω => le_trans ?_ (tsum_mono_subtype
      (fun x => mergeRate L A (cluster (closeAt A ω) x) ^ 2) (show {x : Site | x ∉ A ∪ B} ⊆ {x | x ∉ A} from fun _ h hx => h (hv hx)))
    refine tsum_le_tsum fun x => pow_le_pow_left₀ zero_le (tsum_le_tsum fun a => ?_) _
    exact tsum_mono_subtype (fun y => ENNReal.ofReal (interaction L (y - a.val)))
      (cluster_mono (Auxiliary227.closeAt_anti hv ω) x)
  by_cases ha : A.card = 0
  · rw [card_eq_zero.mp ha]; simp [extRow,mergeRate]
  let z := ENNReal.ofReal (flowG L β * chiReal L β); have z0 : z ≠ 0 := (ENNReal.ofReal_pos.mpr hz).ne'
  have zt : z ≠ ⊤ := ENNReal.ofReal_ne_top; have a0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  have he : (∫⁻ ω, ∑' C : clustersOff A ω, ((C : SetS).encard : ℝ≥0∞) *
      mergeRate L A C * normalizedRate L β A C ∂percolationMeasure L β) = (∫⁻ ω, extRow L A A ω ∂percolationMeasure L β) / z := by
    rw [Auxiliary301.num_eq_sites _ _ _ (normalizedRate L β A),div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr z0)]
    simp only [extRow,normalizedRate,div_eq_mul_inv,sq,← mul_assoc,ENNReal.tsum_mul_right,z]
  simp only [pay,test,ite_true,finLift_coe,arm,he,Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,ENNReal.ofReal_mul hz.le,ENNReal.ofReal_natCast]
  change _ ≤ _ * (z ^ 2 * (_ / (z * _))); rw [← mul_assoc,← mul_div_assoc,← mul_div_assoc,mul_comm _ (∫⁻ ω, extRow L A A ω ∂percolationMeasure L β),
    show (A.card : ℝ≥0∞) * z ^ 2 = z * A.card * z by ring,← mul_assoc, ENNReal.mul_div_cancel_right z0 zt,
    ENNReal.mul_div_cancel_right (mul_ne_zero z0 a0) (ENNReal.mul_ne_top zt (by simp))]
private theorem restore (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (m d : ℕ) : total L β m (tail L d) ≤ total L β m (fun _ => pay L β d) := by
  by_cases hd : d = 2
  · subst d
    rw [parts_eq hb _ _ (fun A B => ext_meas L A (A ∪ B)) (outside L), parts_eq hb _ (fun A B _ => pay L β 2 A B) (fun _ _ => measurable_const) (fun _ _ _ _ => rfl)]
    refine tsum_le_tsum fun ⟨A,B⟩ => ?_
    refine (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (pm _ _ _ _) (ext_meas ..)
        (independent L m β A B)).trans_le ?_
    rw [lintegral_mul_const _ (pm L m A B)]; exact mul_le_mul_right (cost hL hb A B) _
  have hz := mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L))
  have eq (ω : Cfg) (A B : SetS) : tail L d ω A B = pay L β d A B := by
    let C : extra ω A B d := ⟨A,by simp [hd]⟩
    rw [tail,tsum_eq_single C (fun c h => (h (Subtype.ext (by simpa [hd] using c.2))).elim)]
    simp only [pay,test,hd,ite_false,normalizedRate,C,← mul_pow,ENNReal.mul_div_cancel
      (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top]
  exact le_of_eq (congrArg (total L β m) (funext fun ω => funext fun A => funext fun B => eq ω A B))
abbrev Test := SetS → SetS → ℕ → ℕ → ℝ≥0∞
abbrev branch := Core.count
@[expose] def row (L : ℕ) (ω : Cfg) (A B : SetS) (F : ℕ → ℕ → ℝ≥0∞) := ∑' (_v : A) (w : B) (x : Fin 2 → A) (y : Fin 2 → B),
    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * F (branch ω (y 0) (y 1) w) (branch ω (y 1) (y 0) w)
@[expose] def mass (L : ℕ) (β : ℝ≥0) (F : Test) := rootBracket L β (fun ω A =>
    ∑' B : {B : SetS // B ∈ clusters ω ∧ B ≠ A}, row L ω A B (F A B)) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
@[expose] def powerTest (L : ℕ) (β : ℝ≥0) (m d : ℕ) : Test := fun A B x _ => ENNReal.ofReal (clockScale L β ^ m)⁻¹ * (x : ℝ≥0∞) ^ m * test L β d A B
theorem rescale (hL : 1 ≤ L) (hb0 : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (m d : ℕ) :
    ENNReal.ofReal (switchingFactor L β ^ m) * total L β m (fun _ => pay L β d) / ENNReal.ofReal (cycleUnitT L β (m + (2+d))) = mass L β (powerTest L β m d) := by
  have hz := mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L))
  have hj := entryJ_pos hL; have hb' : 0 < (β:ℝ) := hb0
  have ha : 0 < switchingFactor L β := div_pos hj (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos hb' hj)))
  let a := (clockScale L β ^ m)⁻¹ / (flowG L β * chiReal L β) ^ d; have hh : 0 < clockScale L β := div_pos hz ha
  have he : mass L β (powerTest L β m d) = ENNReal.ofReal a * total L β m (fun _ => pay L β d) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    unfold mass total rootBracket row; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; refine lintegral_congr fun ω => ?_
    simp only [← mul_div_assoc,← ENNReal.tsum_mul_left]; congr 1
    refine tsum_congr fun B => ?_
    rw [ENNReal.tsum_set_const]; unfold a
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow hz.le]
    simp only [base,pay,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]; refine tsum_congr fun w => tsum_congr fun x => tsum_congr fun y => ?_
    let z := ENNReal.ofReal (flowG L β * chiReal L β) ^ d; have h1 : z⁻¹ * z = 1 := ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    symm; rw [div_eq_mul_inv]
    simp only [powerTest,branch,J]
    conv_rhs => rw [← one_mul (_ * _),← h1]
    unfold z; ring
  rw [he, mul_comm _ (total ..), mul_comm _ (total ..), mul_div_assoc,mul_div_assoc]; congr 1
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  have hg := Auxiliary243.flowG_pos hL hb; rw [← ENNReal.ofReal_div_of_pos (by unfold cycleUnitT; positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; unfold a clockScale cycleUnitT; rw [pow_add, pow_add,div_pow]; field_simp
private theorem marginal (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : SetS → SetS → ℝ≥0∞) : pair L β f = volumeBiased L β (attachmentRow L β f) :=
  (Auxiliary1004.volumeBiased_attachmentRow hb (Auxiliary243.flowG_pos hL hb).le (fun A _ h => cluster_conditioning_indep L β A 0 h) f).symm
theorem arm_test (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Shape → ℝ≥0∞) :
    pair L β (fun A B => normalizedRate L β A B * finLift f A) = volumeBiased L β (finLift fun A => arm L β A * f A) := by
  rw [marginal hL hb, attachmentRow,volumeBiased_eq_tsum hb,volumeBiased_eq_tsum hb]; congr 1
  refine tsum_congr fun A => ?_; simp only [finLift_coe]; congr 2
  have hm : AEMeasurable (Auxiliary1004.rowSum L (normalizedRate L β) A) (percolationMeasure L β) := by
    apply (Auxiliary1004.measurable_psi L (normalizedRate L β) A).aemeasurable.congr
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    exact (Auxiliary1004.rowSum_eq_psi _ _ _ hω).symm
  unfold Auxiliary1004.rowSum at hm; simp only [← mul_assoc, ENNReal.tsum_mul_right, lintegral_mul_const'' _ hm, arm, div_eq_mul_inv]; ring
private theorem arm_sq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Shape) (ha : A.Nonempty) (f : SetS → SetS → ℝ≥0∞) (hf : Measurable (f A)) :
    attachmentRow L β f A ^ 2 ≤ ENNReal.ofReal (flowG L β)⁻¹ * attachmentRow L β (fun A B => f A B ^ 2) A := by
  have hg := Auxiliary243.flowG_pos hL hb; have h1 : attachmentRow L β (fun _ _ => 1) A ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
    rw [Auxiliary1004.attachmentRow_one hL hb hg _ ha]; exact ENNReal.ofReal_le_ofReal (Auxiliary1004.attachRate_le_inv hL hb hg _ _)
  refine le_trans ?_ (mul_le_mul_left h1 _)
  simp only [attachmentRow_coe]; rw [Auxiliary301.num_eq_sites _ _ _ (f A), Auxiliary301.num_eq_sites _ _ _ (fun _ => 1), Auxiliary301.num_eq_sites _ _ _ (fun C => f A C ^ 2)]
  simp only [mul_one]; apply Auxiliary301.div_sq_le_mul_div
  exact Auxiliary301.cs_tsum (percolationMeasure L β)
    (fun (x : {x : Site // x ∉ A}) ω => mergeRate L A (cluster (closeAt A ω) x)) (fun x ω => f A (cluster (closeAt A ω) x))
    (fun x => (Auxiliary2966.mergeRate_measurable L A).comp (measurable_clusterOff A x)) (fun x => hf.comp (measurable_clusterOff A x))
/-- Two conditional Cauchy inequalities control a squared row test by the pair fourth moment. -/
theorem arm_cube (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) : volumeBiased L β (finLift fun A => arm L β A * arm L β A ^ 2) ≤
      volumeBiased L β (finLift fun A => arm L β A ^ 2) + ENNReal.ofReal (flowG L β)⁻¹ ^ 3 * pair L β (fun A B => normalizedRate L β A B ^ 4) := by
  rw [marginal hL hb, ← volumeBiased_const_mul hb, ← Auxiliary415.volumeBiased_add hb]; refine Auxiliary301.volumeBiased_mono_root _ _ fun K hK => ?_
  by_cases hf : K.Finite
  · obtain ⟨A,rfl⟩ := hf.exists_finset_coe; simp only [finLift_coe,attachmentRow_coe]
    rcases le_total (arm L β A) 1 with h|h
    · exact (mul_le_of_le_one_left' h).trans le_self_add
    have ha : A.Nonempty := ⟨0,hK⟩; have hm : Measurable (normalizedRate L β A) := (Auxiliary2966.mergeRate_measurable L _).div_const _; have h2 := arm_sq hL hb _ ha _ hm
    have h4 := arm_sq hL hb _ ha (fun A B => normalizedRate L β A B ^ 2) (hm.pow_const 2); rw [attachmentRow_coe] at h2; simp only [← pow_mul, attachmentRow_coe] at h4
    rw [attachmentRow_coe] at h2; refine le_trans ?_ le_add_self
    have h' : arm L β A ≤ arm L β A ^ 2 := by rw [sq]; exact le_mul_of_one_le_left' h
    refine (mul_le_mul' (h'.trans h2) h2).trans ?_
    rw [← sq, mul_pow, pow_succ (_ : ℝ≥0∞) 2, mul_assoc (_ ^ 2) (ENNReal.ofReal _)]; exact mul_le_mul_right h4 _
  simp [finLift,hf]
section
open Auxiliary83 hiding Site
private theorem poly_n (n : ℕ) (hn : 1 ≤ n) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∃ D > (0:ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β:ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        pair L β (fun A B => normalizedRate L β A B ^ (2*n)) ≤ ENNReal.ofReal (D / flowG L β) := by
  obtain ⟨D,hD,N,hN⟩ := rate_n n hn δ M c₀ K K' hc hc'
  refine ⟨D,hD,max 1 N,fun L hL T H β hb ht hT => ?_⟩
  have hg := Auxiliary243.flowG_pos (by omega : 1 ≤ L) hb
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  change (contactIntegral L β (fun A B => normalizedRate L β A B^(2*n))) / _ ≤ _
  rw [pair_shapes hb]
  simp_rw [← finite_rate (by omega : 1 ≤ L) hb]
  refine (ENNReal.div_le_div_right (hN L (by omega) T H β hb ht hT) _).trans_eq ?_
  rw [← show ENNReal.ofReal (chiReal L β) = susceptibility L β by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne],
    ← ENNReal.ofReal_pow hχ.le,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp
@[expose] def low (L : ℕ) (β : ℝ≥0) (d : ℕ) := pair L β (fun A B => normalizedRate L β A B * test L β d A B)
@[expose] def drag (L : ℕ) (β : ℝ≥0) (A : SetS) := finLift (attachRate L β 1) A
private def bad (L : ℕ) (β : ℝ≥0) (A : SetS) := if 2 ≤ drag L β A then ENNReal.ofReal (drag L β A) else 0
private theorem bad_price (hL : 1 ≤ L) (hb : (β:ℝ≥0∞) < criticalIntensity L) : pair L β (fun A _ => bad L β A) ≤ 4 * eta1 L β := by
  obtain ⟨hm,hl,_⟩ := (attachment_normalization hL hb).2.2.2; have hg := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  unfold pair eta1; rw [hl (bad L β),Auxiliary415.mul_div_cancel_left_ennreal _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      hm,← volumeBiased_const_mul hb]; apply Auxiliary415.volumeBiased_mono_pt; intro A
  unfold bad drag finLift
  split
  · rename_i h; dsimp only
    split
    · rename_i he
      rw [← ENNReal.ofReal_mul (by linarith),← show ENNReal.ofReal 4 = 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    simp
  simp
private theorem low_weight (hL : 1 ≤ L) (hb : (β:ℝ≥0∞) < criticalIntensity L) {d : ℕ} (hd : d ≠ 0) (hd' : d ≤ 2) :
    low L β d ≤ pair L β (fun A B => normalizedRate L β A B ^ 2 * (if d = 2 then ENNReal.ofReal (drag L β A) else 1)) := by
  by_cases h : d = 2
  · simp only [low,test,h,ite_true,arm_test hL hb,← sq,marginal hL hb]
    refine Auxiliary301.volumeBiased_mono_root _ _ (fun A hA => ?_)
    by_cases hf : A.Finite
    · obtain ⟨U,rfl⟩ := hf.exists_finset_coe
      have he := Auxiliary1004.attachmentRow_one hL hb (Auxiliary243.flowG_pos hL hb) U ⟨0,hA⟩; simp only [drag,finLift_coe,attachmentRow_coe]
      rw [Auxiliary301.num_mul_const L β U (fun C => normalizedRate L β U C ^ 2) _ _ ENNReal.ofReal_ne_top]; rw [← he]; simp only [attachmentRow_coe,mul_one]
      exact Auxiliary301.sq_row_le L β _ _ U
    simp [finLift,hf]
  obtain rfl : d = 1 := by omega
  simp [low,test,sq]
-- For larger tolerances, split the rate at r⁻¹ and use η₁ when the first attachment rate exceeds two.
private theorem weighted (hL : 1 ≤ L) (hb : (β:ℝ≥0∞) < criticalIntensity L) {d : ℕ} (hd : d ≠ 0) (hd' : d ≤ 2) (q : ℕ) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    low L β d ≤ ENNReal.ofReal (2 * r⁻¹^2) * pair L β (normalizedRate L β) + ENNReal.ofReal (r⁻¹^2) * (4 * eta1 L β) +
      ENNReal.ofReal ((flowG L β)⁻¹ * r^(2*q)) * pair L β (fun A B => normalizedRate L β A B ^ (2*q+2)) := by
  refine (low_weight hL hb hd hd').trans (le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_right (bad_price hL hb) _)) le_rfl))
  have he (f) : pair L β f = contactIntegral L β f / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := rfl
  simp only [he,← mul_div_assoc,← ENNReal.add_div,← contactIntegral_mul hb _ ENNReal.ofReal_ne_top,← contactIntegral_add hb]; apply ENNReal.div_le_div_right
  apply contactIntegral_mono hb; filter_upwards with ω; intro B
  let A := cluster ω 0; let y := normalizedRate L β A B.val
  let x := if d = 2 then ENNReal.ofReal (drag L β A) else 1; have hg := Auxiliary243.flowG_pos hL hb
  have h1 : 1 ≤ (flowG L β)⁻¹ := (one_le_inv₀ hg).mpr (div_le_one_of_le₀ (chi_deriv_le_chi_sq hL hb).2 (sq_nonneg _)); have hx : x ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
    unfold x drag finLift; split
    · split
      · exact ENNReal.ofReal_le_ofReal (Auxiliary1004.attachRate_le_inv hL hb hg _ _)
      simp
    exact ENNReal.one_le_ofReal.mpr h1
  change y^2 * x ≤ _ * y + _ * bad L β A + _ * y^(2*q+2)
  by_cases hy : y ≤ ENNReal.ofReal r⁻¹
  · refine le_trans ?_ le_self_add
    by_cases ha : 2 ≤ drag L β A
    · rw [ENNReal.ofReal_pow (by positivity : 0 ≤ r⁻¹)]
      refine le_trans (mul_le_mul' (pow_le_pow_left' hy 2) ?_) le_add_self
      rw [bad,ite_eq_left ha]; unfold x; split
      · exact le_rfl
      exact ENNReal.one_le_ofReal.mpr (by linarith)
    have hx2 : x ≤ 2 := by
      unfold x; split
      · exact (ENNReal.ofReal_le_ofReal (le_of_not_ge ha)).trans_eq (by norm_num)
      norm_num
    refine le_trans ?_ le_self_add
    rw [sq,mul_right_comm y, mul_comm y]; apply mul_le_mul_left
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    exact mul_le_mul' hx2 (hy.trans (ENNReal.ofReal_le_ofReal (le_self_pow₀ (one_le_inv₀ hr |>.mpr hu) (by decide))))
  refine le_trans ?_ le_add_self
  have hz : 1 ≤ ENNReal.ofReal r * y := by
    refine le_trans ?_ (mul_le_mul_right (le_of_not_ge hy) _)
    rw [← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (flowG L β)⁻¹),ENNReal.ofReal_pow hr.le,pow_add y,
      mul_comm (ENNReal.ofReal (flowG L β)⁻¹),mul_mul_mul_comm, ← mul_pow,mul_comm (y^2)]
  exact (mul_le_mul' hx le_rfl).trans (le_mul_of_one_le_left' (one_le_pow₀ hz))
private theorem scale_cut {c d D G ε : ℝ} {q : ℕ} (hc : 0 < c) (hd : 0 < d) (hd' : d ≤ 1) (hD : 0 < D) (hg : c * d ^ (0.287:ℝ) ≤ G) (hε : 0 < ε) (hq : 1 ≤ ε * q) :
    ENNReal.ofReal (2 * (d^ε)⁻¹^2) * ENNReal.ofReal (6 * d) + ENNReal.ofReal ((d^ε)⁻¹^2) * (4 * ENNReal.ofReal d) +
      ENNReal.ofReal (G⁻¹ * (d^ε)^(2*q)) * ENNReal.ofReal (D/G) ≤ ENNReal.ofReal ((16 + D/c^2) * d ^ (1 - 2*ε)) := by
  have hg' := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hg; rw [← show ENNReal.ofReal 4 = 4 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; rw [add_mul]
  apply add_le_add
  · rw [Real.rpow_sub hd,Real.rpow_one,mul_comm 2 ε,Real.rpow_mul hd.le,Real.rpow_two]; exact le_of_eq (by ring)
  rw [show G⁻¹ * (d^ε)^(2*q) * (D/G) = (D/G^2) * (d^ε)^(2*q) by ring]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD.le (by positivity)
    (pow_le_pow_left₀ (by positivity) hg 2)) (by positivity)).trans ?_
  rw [mul_pow,← div_div,div_mul_eq_mul_div,mul_div_assoc,← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le,← Real.rpow_sub hd]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd' (by push_cast; nlinarith)) (by positivity)
private theorem high_le_low (hL : 1 ≤ L) (hb : (β:ℝ≥0∞) < criticalIntensity L) {d : ℕ} (hd : d ≤ 2) : pair L β (fun A B => normalizedRate L β A B * test L β d A B ^ 2) ≤
      low L β d + ENNReal.ofReal (flowG L β)⁻¹ ^ 3 * pair L β (fun A B => normalizedRate L β A B ^ 4) := by
  unfold low; by_cases h : d = 2
  · have he (A : SetS) : finLift (arm L β) A ^ 2 = finLift (fun U => arm L β U ^ 2) A := by
      simp only [finLift]; split <;> simp
    simp only [test,h,ite_true,he,arm_test hL hb,← sq]; exact arm_cube hL hb
  simp only [test,h,ite_false]
  by_cases hz : d = 0
  · simp only [hz,pow_zero,one_pow]; exact le_self_add
  have hg := Auxiliary243.flowG_pos hL hb; have hg1 : flowG L β ≤ 1 := div_le_one_of_le₀ (chi_deriv_le_chi_sq hL hb).2 (sq_nonneg _)
  have hg' : 1 ≤ ENNReal.ofReal (flowG L β)⁻¹ ^ 3 := one_le_pow₀ (ENNReal.one_le_ofReal.mpr (one_le_inv₀ hg |>.mpr hg1))
  refine le_trans ?_ (add_le_add le_rfl (le_mul_of_one_le_left' hg'))
  simp only [show d = 1 by omega,pow_one]
  unfold pair; rw [← ENNReal.add_div]
  apply ENNReal.div_le_div_right; refine le_trans ?_ (contactIntegral_add hb (fun A B => normalizedRate L β A B * normalizedRate L β A B)
    (fun A B => normalizedRate L β A B ^ 4)).le
  refine contactIntegral_mono (F := fun A B => normalizedRate L β A B * normalizedRate L β A B ^ 2) hb (Eventually.of_forall fun ω B => ?_)
  let y := normalizedRate L β (cluster ω 0) B.val; change y * y ^ 2 ≤ y * y + y ^ 4
  rcases le_total y 1 with h|h
  · rw [sq]; exact (mul_le_mul_right (mul_le_of_le_one_right' h) _).trans le_self_add
  rw [← pow_succ']; exact (pow_le_pow_right₀ h (by decide : 3 ≤ 4)).trans le_add_self
private theorem add_cost {G d c C D t : ℝ} (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (hd : 0 < d) (hd' : d ≤ 1) (ht : -3 ≤ t) (hg : c * d ^ (0.287 : ℝ) ≤ G) :
    ENNReal.ofReal (C * d ^ t) + ENNReal.ofReal (D / G ^ 4) ≤ ENNReal.ofReal ((C + D / c^4) / d ^ 3) := by
  have hg' := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hg; rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
  apply ENNReal.ofReal_le_ofReal; refine add_le_add ?_ ?_
  · rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hd.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd' (by push_cast; linarith)) hC.le
  rw [div_div] ; exact div_le_div_of_nonneg_left hD.le (by positivity) (le_trans (by
    rw [mul_pow,← Real.rpow_mul_natCast hd.le,← Real.rpow_natCast d]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num)) (by positivity))
    (pow_le_pow_left₀ (by positivity) hg 4))
end
variable {r : ℕ} [NeZero r]
@[expose] def rest (q : Fin r → SetS) := ⋃ j : {j : Fin r // 0 < j}, q j.val
@[expose] def weight (L : ℕ) (i : Fin r) (F : SetS → SetS → ℝ≥0∞) (q : Fin r → SetS) := cycleWeight L q * ((q 0).encard * (q i).encard : ℝ≥0∞) * F (q 0) (rest q)
@[expose] def raw (L : ℕ) (β : ℝ≥0) (i : Fin r) (F : SetS → SetS → ℝ≥0∞) := rootBracket L β fun ω A => ∑' q : cycleTuples r ω A, weight L i F q.val
private theorem mass_mono {f g : Test} (h : ∀ A B x y, f A B x y ≤ g A B x y) : mass L β f ≤ mass L β g := by
  apply ENNReal.div_le_div_right; refine lintegral_mono fun ω => ENNReal.div_le_div_right (tsum_le_tsum fun B =>
    tsum_le_tsum fun _ => tsum_le_tsum fun _ => tsum_le_tsum fun _ =>
      tsum_le_tsum fun _ => mul_le_mul_right (h _ _ _ _) _) _
private theorem mass_mul (F : Test) {c : ℝ≥0∞} (hc : c ≠ ⊤) : mass L β (fun A B x y => c * F A B x y) = c * mass L β F := by
  unfold mass rootBracket row; simp only [mul_left_comm _ c, ENNReal.tsum_mul_left, mul_div_assoc]
  rw [lintegral_const_mul' _ _ hc, mul_div_assoc]
private theorem mass_add (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : SetS → SetS → ℝ≥0∞) (g : Test) :
    mass L β (fun A B x y => f A B + g A B x y) = mass L β (fun A B _ _ => f A B) + mass L β g := by
  let H := fun A B => row L (fun _ => false) A B (fun _ _ => f A B); unfold mass rootBracket row
  simp only [mul_add, tsum_add, ENNReal.add_div]; rw [← ENNReal.add_div]
  congr 1; exact lintegral_add_left' ((Auxiliary45.aemeasurable_pair_row hb H).div
    measurable_encard_cluster.aemeasurable) _
private theorem sum_edges {r : ℕ} (L : ℕ) (q : Fin r → SetS) : (∑' (u : (j : Fin r) → q j) (z : (j : Fin r) → q (finRotate r j)),
      ∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) = cycleWeight L q := by
  have h (u : (j : Fin r) → q j) := prod_weights
    (fun j (z : q (finRotate r j)) => ENNReal.ofReal (interaction L (z.val - (u j).val)))
  simp_rw [h]; exact prod_weights (fun j (x : q j) => ∑' z : q (finRotate r j), ENNReal.ofReal (interaction L (z.val - x.val)))
variable {r : ℕ} [NeZero r]
private def left (L : ℕ) (i : Fin r) (F : SetS → SetS → ℝ≥0∞) (ω : Cfg) :=
  ∑' q : {q : Fin r → SetS // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q}, let A := ⋃ j : {j : Fin r // j ≤ 0}, q.val j.val
    if 0 ∈ A then
      (∑' (_v : q.val 0) (_w : q.val i) (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
        (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) * F A (rest q.val)) / (A.encard : ℝ≥0∞)
    else 0
private theorem left_eq (i : Fin r) (F : SetS → SetS → ℝ≥0∞) : (∫⁻ ω, left L i F ω ∂percolationMeasure L β) = raw L β i F := by
  refine lintegral_congr fun ω => ?_
  let S : Set (Fin r → SetS) := {q | (∀ j, q j ∈ clusters ω) ∧ Function.Injective q}; let K := cluster ω 0
  have hA (q : Fin r → SetS) : (⋃ j : {j : Fin r // j ≤ 0}, q j.val) = q 0 := by
    ext x
    simp
  have hx (q : S) : (0 : Site) ∈ q.val 0 ↔ q.val 0 = K := by
    obtain ⟨x,hx⟩ := q.property.1 0; rw [← hx]
    exact ⟨fun h => (cluster_eq_of_mem h).symm, fun h => h.symm ▸ mem_cluster_self ω 0⟩
  let e : {q : S // q.val 0 = K} ≃ cycleTuples r ω K := ⟨fun q => ⟨q.val.val, q.val.property.1, q.val.property.2, q.property⟩,
      fun q => ⟨⟨q.val, q.property.1,q.property.2.1⟩,q.property.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  change left L i F ω = (∑' q : cycleTuples r ω K, weight L i F q.val) / (K.encard : ℝ≥0∞); rw [← e.tsum_eq]
  have hu := tsum_subtype {q : S | q.val 0 = K} (fun q => weight L i F q.val); change left L i F ω = (∑' q : ↥{q : S | q.val 0 = K}, weight L i F q.val.val) / _
  rw [hu, div_eq_mul_inv, ← ENNReal.tsum_mul_right]; refine tsum_congr fun q : S => ?_
  simp only [hA, hx q, Set.indicator_apply, Set.mem_ofPred_eq]
  split
  next h =>
    simp only [ENNReal.tsum_mul_right, sum_edges, ENNReal.tsum_set_const, weight, div_eq_mul_inv]; rw [h]
    ring
  · simp
private theorem raw_one (i : Fin r) : raw L β i (fun _ _ => 1) = cycleSum L β r (markVector [0,i]) := by
  unfold raw cycleSum; congr 1
  funext ω A; refine tsum_congr fun q => ?_
  rw [weight, mul_one, marks_prod (fun k => ((q.val k).encard : ℝ≥0∞))]
private def moment (n : ℝ) (a b : ℕ) (F : SetS → SetS → ℝ≥0∞) : Test := fun A B x y => ENNReal.ofReal (n ^ (a+b))⁻¹ * (x.choose a : ℝ≥0∞) * (y.choose b : ℝ≥0∞) * F A B

variable (h_two_seeded_cycle_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ₀ : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (i : Fin r) (_hi : i ≠ 0) (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
    (_hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)), ∀ k a : Fin r, a ≤ k → k < i → let Site := Fin 6 → ℤ
    let last := Fin.rev (0 : Fin r)
    let cycle := (∫⁻ ω, ∑' q : {q : Fin r → Set Site // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
        let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
        let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
        if 0 ∈ A then
          (∑' (v : q.val a) (w : q.val i) (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
            let opened (e : Bond) := if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
            let x (j : Fin 2) : Site := if j = 0 then u k else z last
            let y (j : Fin 2) : Site := if j = 0 then z k else u last
            (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) * g opened A H v w x y) / (A.encard : ℝ≥0∞)
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
    let contacts := fun (f : (Bond → Bool) → Set Site → Set Site → Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A}, ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * f ω A H v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let count (ω : Bond → Bool) (p q m : Site) := ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
    cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
      ENNReal.ofReal (nχ ^ (r - 2))⁻¹ * ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
        ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) * ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
        ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) * g ω A H v w x y))
variable (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let contacts := fun (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let mass := contacts (fun _ _ _ _ _ _ _ => 1)
        mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
          mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧ ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞, contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (h_triple_contact_pair_moments : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ := rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)) ∧ pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (Cj * d ^ (1 + 1/500 : ℝ)))
    (h_fixed_rank_crude_cycle_bound : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (ν : ℝ) (_hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) → cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
          normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤ C * flowLambda L β ^ (-ν))
variable (h_conditional_contact_row_second_moment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤ ENNReal.ofReal (C * lam ^ (1 + κ)))
include h_two_seeded_cycle_switching in
private theorem switch (hL : 1 ≤ L) (hb0 : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ 0) (F : SetS → SetS → ℝ≥0∞) : raw L β i F / ENNReal.ofReal (cycleUnitT L β r) =
      mass L β (moment (clockScale L β) (i.val-1) (r-i.val-1) F) := by
  have h := h_two_seeded_cycle_switching L hL β hb0 hb r inferInstance hr i hi
    (fun _ A B _ _ _ _ => F A B) (fun _ _ _ _ _ _ => measurable_const)
    0 0 le_rfl (Fin.pos_iff_ne_zero.mpr hi)
  dsimp only at h; simp only [Fin.val_zero, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  have e : r - 2 = i.val - 1 + (r-i.val-1) := by have : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi; omega
  have he : (∫⁻ ω, left L i F ω ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r) = (ENNReal.ofReal (flowLambda L β))⁻¹ *
        mass L β (moment (clockScale L β) (i.val-1) (r-i.val-1) F) := by
    rw [e] at h; exact h
  have hd := flowLambda_pos hL (NNReal.coe_pos.mpr hb0) (by simpa using hb)
  have hd0 := (ENNReal.ofReal_pos.mpr hd).ne'; rw [left_eq, show cycleUnitU L β r = cycleUnitT L β r * flowLambda L β from rfl,
    ENNReal.ofReal_mul' hd.le, div_eq_mul_inv, ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top)
      (.inl ENNReal.ofReal_ne_top), ← mul_assoc, mul_comm _ (ENNReal.ofReal (flowLambda L β))⁻¹] at he
  have hmul := congrArg (ENNReal.ofReal (flowLambda L β) * ·) he
  simpa only [← mul_assoc (ENNReal.ofReal (flowLambda L β)) (ENNReal.ofReal (flowLambda L β))⁻¹,
    ENNReal.mul_inv_cancel hd0 ENNReal.ofReal_ne_top, one_mul, div_eq_mul_inv] using hmul
private theorem clock_bound (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' T) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) : 0 < β ∧ 0 < clockScale L β ∧ (clockScale L β)⁻¹ ≤ 2 * |M| := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hb0 := (Auxiliary269.lambda_le_of_stopped hL H hb hs ht).1; have hχ := chiReal_pos hb'
  have hG := Auxiliary243.flowG_pos hL hb; have hJ := entryJ_pos hL
  have he := Real.add_one_le_exp ((β:ℝ) * entryJ L); have hE : entryJ L / 2 ≤ Real.exp ((β:ℝ) * entryJ L) - 1 := by nlinarith
  have ha : 0 < switchingFactor L β := div_pos hJ (by linarith)
  have ha' : switchingFactor L β ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hz := one_le_zetaReal hb'; have hB := (H.1.2.2.2 β β.coe_nonneg hb' (by
    have : 0 ≤ entryS0 L := sq_nonneg _; linarith) ht).2.2.2.2
  have h1 : 1 ≤ |M| * (flowG L β * chiReal L β) := by
    unfold flowB flowV at hB; rw [Real.sqrt_div (by linarith), Real.sqrt_sq hχ.le, div_le_iff₀ hG, div_le_iff₀ hχ] at hB
    have hz' : 1 ≤ Real.sqrt (zetaReal L β) := Real.one_le_sqrt.mpr hz; nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) (mul_pos hG hχ).le]
  refine ⟨NNReal.coe_pos.mp (by linarith),div_pos (mul_pos hG hχ) ha,?_⟩
  rw [clockScale, inv_div, div_le_iff₀ (mul_pos hG hχ)]; nlinarith
private theorem bound_moment (hb : (β : ℝ≥0∞) < criticalIntensity L) (a q : ℕ) {m : ℕ} (hm : m = a*((q+1)*2)) {n M R D : ℝ} (hn : 0 < n) (hn' : n⁻¹ ≤ 2 * |M|)
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hRD : 1 ≤ D * R ^ q) (Y : SetS → SetS → ℝ≥0∞) : mass L β (fun A B x _ => ENNReal.ofReal (n^a)⁻¹ * (x : ℝ≥0∞) ^ a * Y A B) ≤
      ENNReal.ofReal (lead a m M * R) * mass L β (fun A B _ _ => Y A B) + (ENNReal.ofReal D * mass L β (fun A B _ _ => Y A B ^ 2) +
        ENNReal.ofReal (D * high m) * (mass L β (moment n m 0 (fun _ _ => 1)))) := by
  let f (x : ℕ) := ENNReal.ofReal (n ^ m)⁻¹ * x.choose m; have he : moment n m 0 (fun _ _ => 1) = fun _ _ x _ => f x := by
    funext A B x y; simp [moment, f]
  refine (mass_mono (L := L) (β := β) (fun A B x y =>
    cutoff a q hm hn hn' hR hD hRD x (Y A B))).trans_eq ?_
  rw [mass_add hb (fun A B => ENNReal.ofReal (lead a m M * R) * Y A B), mass_add hb (fun A B => ENNReal.ofReal D * Y A B ^ 2), he]
  simp only [mass_mul _ ENNReal.ofReal_ne_top, f]
private theorem crude {C : ℝ} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (h : ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
          cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧ normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
            C * flowLambda L β ^ (-(1:ℝ))) (k : Fin r) (hk : k ≠ 0) :
    raw L β k (fun _ _ => 1) / ENNReal.ofReal (cycleUnitT L β r) ≤ ENNReal.ofReal C := by
  let a := markVector [0,0,k]; have ha : (∑ j, a j) = 3 := (sum_markVector _).trans rfl
  have hm : ∃ j l, j ≠ l ∧ 0 < a j ∧ 0 < a l := ⟨k,0,hk,List.count_pos_iff.mpr (by simp),List.count_pos_iff.mpr (by simp)⟩
  obtain ⟨hf,_,h⟩ := h k a hk ha hm; have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'; have hG := Auxiliary243.flowG_pos hL hb
  have hz : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal hb'); have ha0 : 0 ≤ normalizedCycleSum L β r a := by
    unfold normalizedCycleSum cycleUnitU; positivity
  have ht : 0 < cycleUnitT L β r := by unfold cycleUnitT; positivity
  rw [normalizedCycleSum_two_marks, Real.rpow_neg hd.le, Real.rpow_one, ← div_eq_mul_inv] at h; have h' := (le_add_of_nonneg_right ha0).trans h
  rw [show cycleUnitU L β r = cycleUnitT L β r * flowLambda L β from rfl, div_mul_eq_div_div] at h'
  rw [raw_one]; have hn := ENNReal.div_ne_top hf.ne (ENNReal.ofReal_pos.mpr ht).ne'
  rw [← ENNReal.ofReal_toReal hn, ENNReal.toReal_div, ENNReal.toReal_ofReal ht.le]; exact ENNReal.ofReal_le_ofReal ((div_le_div_iff_of_pos_right hd).mp h')
include h_two_seeded_cycle_switching h_resolved_two_contact_mass_and_marginal h_fixed_rank_crude_cycle_bound in
/-- A bound on the second moment by a constant times λ⁻³ suffices for the pivotal tail.
Switch at the auxiliary rank m+2 to pay for the large binomial coefficient. -/
theorem tested_power (a : ℕ) (ν : ℝ) (hν : 0 < ν) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (F : ℕ → ℝ≥0 → SetS → SetS → ℝ≥0∞) {t C J : ℝ} (ht' : t ≤ 2) (hC : 0 < C) (hJ : 0 < J) : ∃ B > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        pair L β (fun A H => normalizedRate L β A H * F L β A H) ≤ ENNReal.ofReal (C * flowLambda L β ^ t) →
        pair L β (fun A H => normalizedRate L β A H * F L β A H ^ 2) ≤ ENNReal.ofReal (J / flowLambda L β ^ 3) →
        mass L β (fun A B x _ => ENNReal.ofReal (clockScale L β ^ a)⁻¹ * (x : ℝ≥0∞) ^ a * F L β A B) ≤ ENNReal.ofReal (B * flowLambda L β ^ (t-ν)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (5 / ν); have hq' : 5 ≤ ν * q := by rw [mul_comm]; exact ((div_lt_iff₀ hν).mp hq).le
  let m := a*((q+1)*2); obtain ⟨Kc,hKc,N',hN'⟩ := h_fixed_rank_crude_cycle_bound (m+2) inferInstance (by omega)
    1 one_pos δ M c₀ K K' hc₀ hc₁
  obtain ⟨N'',hN''⟩ := h_resolved_two_contact_mass_and_marginal δ M c₀ K K' hc₀ hc₁; have hA : 0 < lead a m M := by unfold lead; positivity
  have hH : 0 < high m := by unfold high; positivity
  refine ⟨lead a m M * C + (J + high m * Kc),by positivity, max N' (max N'' (max 1 ⌈c₀⁻¹⌉₊)), ?_⟩
  intro L hL T H β hb hs ht; have h1 : 1 ≤ L := by omega
  obtain ⟨hb0,hn,hn'⟩ := clock_bound h1 H hb hs ht; obtain ⟨hl,hl'⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hb hs ht
  obtain ⟨hR,hRD⟩ := parameters hl hl' hν hq'; intro h2 hj
  obtain ⟨_,_,hmarg⟩ := hN'' L (by omega) T H β hb hs ht
  have hY : mass L β (fun A H _ _ => F L β A H) ≤ ENNReal.ofReal (C * flowLambda L β ^ t) := (hmarg (F L β)).trans_le h2
  have hY' : mass L β (fun A H _ _ => F L β A H ^ 2) ≤ ENNReal.ofReal (J / flowLambda L β ^ 3) := (hmarg (fun A H => F L β A H ^ 2)).trans_le hj
  have htail : mass L β (moment (clockScale L β) m 0 (fun _ _ => 1)) ≤ ENNReal.ofReal Kc := by
    let k : Fin (m+2) := ⟨m+1, by omega⟩
    have hk : k ≠ 0 := Fin.ne_of_val_ne (by simp [k])
    have hu := crude h1 hb hl (hN' L (by omega) T H β hb hs ht) k hk
    rw [switch h_two_seeded_cycle_switching h1 hb0 hb (by omega) k hk, show k.val - 1 = m by simp [k], show m+2-k.val-1 = 0 by dsimp [k]; omega] at hu
    exact hu
  refine (bound_moment (D := flowLambda L β ^ 5) hb a q (rfl : m = _)
    hn hn' hR (by positivity) hRD (F L β)).trans ?_
  refine le_trans ?_ (combine hl hl' ht' hν hA hH hC hJ hKc)
  exact add_le_add (mul_le_mul_right hY _) (add_le_add (mul_le_mul_right hY' _)
    (mul_le_mul_right htail _))
private theorem core_bound {d : ℕ} (g : Core v s) (hd : g.D.card = 2+d) (hL : 1 ≤ L) (hb0 : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    anchored L β g.r (score L g.a g.b g.i g.j) / ENNReal.ofReal (cycleUnitT L β s) ≤ (g.mult d : ℝ≥0∞) * mass L β (powerTest L β g.E.card d) := by
  rw [account,← rescale hL hb0 hb,← mul_div_assoc, mul_left_comm]; have eq : g.E.card + (2+d) = s := by have := g.parts; omega
  rw [eq]; exact ENNReal.div_le_div_right ((open_control hL hb0 hb hd).trans (mul_le_mul_right
    (mul_le_mul_right (restore hL hb _ _) _) _)) _
@[expose] def gain (d : ℕ) : ℝ := if d = 2 then 1 + 1/2000 else 1 + (d:ℝ)/250
include h_resolved_two_contact_mass_and_marginal h_triple_contact_pair_moments h_conditional_contact_row_second_moment in
private theorem small {d : ℕ} (hd' : d ≤ 2) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hδ : d ≠ 0 → δ ≤ 1e-8) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        low L β d ≤ ENNReal.ofReal (C * flowLambda L β ^ gain d) := by
  unfold low; by_cases hd2 : d = 2
  · subst d; obtain ⟨C,hC,P,hP⟩ := h_conditional_contact_row_second_moment δ M c₀ K K' hc₀ hc₁ (hδ (by decide))
    refine ⟨C,hC,max 1 P,fun L hL T H β hb hs ht => ?_⟩
    simp only [test,ite_true,gain,arm_test (by omega : 1 ≤ L) hb,← sq]
    have ha : volumeBiased L β (finLift fun A => arm L β A ^ 2) ≤ ENNReal.ofReal (C * flowLambda L β ^ (1 + (1/250:ℝ)/8)) := hP L (by omega) T H β hb hs ht
    exact ha.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  by_cases hd1 : d = 1
  · subst d; obtain ⟨C,hC,hC'⟩ := h_triple_contact_pair_moments δ M c₀ K K' (hδ (by decide)) hc₀ hc₁
    obtain ⟨_,_,N,hN⟩ := hC' 2 le_rfl; refine ⟨C,hC,N,fun L hL T H β hb hs ht => ?_⟩
    simp only [gain,test,hd2,ite_false,pow_one,Nat.cast_one,← sq]; exact (hN L hL T H β hb hs ht).1
  obtain rfl : d = 0 := by omega
  obtain ⟨N,hN⟩ := h_resolved_two_contact_mass_and_marginal δ M c₀ K K' hc₀ hc₁; refine ⟨6,by norm_num,N,fun L hL T H β hb hs ht => ?_⟩
  obtain ⟨_,hm,hp⟩ := hN L hL T H β hb hs ht; simp only [gain,test,hd2,ite_false,pow_zero,Nat.cast_zero,zero_div,add_zero,Real.rpow_one]
  exact (hp (fun _ _ => 1)).symm.trans_le hm
theorem scale (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β:ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → 1/2 * flowLambda L β ^ (0.28572:ℝ) ≤ flowG L β := by
  obtain ⟨_,_,_,_,_,_,_,_,N,hN⟩ := stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc hc'
  refine ⟨max N (max 1 ⌈c₀⁻¹⌉₊),fun L hL T H β hb hs ht => ?_⟩; have h1 : 1 ≤ L := by omega
  obtain ⟨x,hx,hx',hx₀⟩ := Auxiliary269.exists_entry_time h1 hb hs; let b : ℝ≥0 := ⟨x,by linarith⟩
  have hle : b ≤ β := NNReal.coe_le_coe.mp hx'
  have hb₀ : (b:ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hle).trans_lt hb
  have hh : flowTime L b = entryS0 L := hx₀
  have hG := (H.2 b hb₀ (by rw [hh]; have : 0 ≤ entryS0 L := sq_nonneg _; linarith) hh.le).1
  obtain ⟨hl,hu⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hb hs ht
  obtain ⟨h₀,h₁⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hb₀ hh.ge (hh.le.trans (hs.trans ht))
  have ht₀ : 0 < 21/2 - δ := by linarith [H.1.2.1]
  refine le_trans (mul_le_mul hG (le_trans ?_ (Real.rpow_le_rpow hl.le
    ((le_div_iff₀ h₀).mpr (mul_le_of_le_one_right hl.le h₁)) (div_nonneg (by linarith [H.1.1]) ht₀.le))) (by positivity)
    (by linarith)) ((hN L (by omega) T H).1 b hb₀ hh β hb hs ht).2.2.1
  exact Real.rpow_le_rpow_of_exponent_ge hl hu ((div_le_iff₀ ht₀).mpr (by linarith [H.1.2.1]))
@[expose] def outlier (d : ℕ) (ν δ M c₀ : ℝ) (K K' : ℕ → ℝ) : Prop := ∀ C > (0:ℝ), ∀ N : ℕ, ∃ L ≥ N, ∃ T, EntryHistory L δ M c₀ K K' T ∧
    ∃ β : ℝ≥0, (β:ℝ≥0∞) < criticalIntensity L ∧ entryS0 L ≤ flowTime L β ∧ flowTime L β ≤ T ∧ ENNReal.ofReal (C * flowLambda L β ^ (gain d - ν/2)) < low L β d ∧
      1/2 * flowLambda L β ^ (0.28572:ℝ) ≤ flowG L β ∧ ∃ b : ℝ, 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L / 2 ≤ flowTime L b ∧ flowTime L b ≤ flowTime L β ∧
        (1e-8 < |gRate L b / flowLambda L b + 3| ∨ 1e-8 < |vRate L b / flowLambda L b + 6| ∨ 1e-8 < |timeDeriv L (flowLambda L) b / flowLambda L b ^ 2 + 21 / 2|)
include h_two_seeded_cycle_switching h_resolved_two_contact_mass_and_marginal h_triple_contact_pair_moments h_fixed_rank_crude_cycle_bound h_conditional_contact_row_second_moment in
/-- The degree at the chosen root is two plus d. -/
theorem uniform_core {d : ℕ} (g : Core v s) (hd : g.D.card = 2+d) (hd' : d ≤ 2) (ν : ℝ) (hν : 0 < ν) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (hOK : d ≠ 0 → 1e-8 < δ → ν ≤ gain d - 1 → ¬ outlier d ν δ M c₀ K K') : ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (anchored L β g.r (score L g.a g.b g.i g.j)).toReal / cycleUnitT L β s ≤ C * flowLambda L β ^ (gain d - ν) := by
  let ε := min ((ν-(gain d-1))/4) 1
  let e := if ν ≤ gain d - 1 then ν/2 else gain d - 1 + 2*ε
  have hg1 : 1 ≤ gain d := by unfold gain; split <;> linarith [Nat.cast_nonneg (α := ℝ) d]
  have hg2 : gain d ≤ 2 := by
    have : (d:ℝ) ≤ 2 := by exact_mod_cast hd'
    unfold gain; split <;> linarith
  have heps (h : ¬ ν ≤ gain d - 1) : 0 < ε := lt_min (by linarith) one_pos
  have he : 0 < e := by unfold e; split <;> [linarith; (rename_i h; linarith [heps h])]
  have he' : e < ν := by unfold e; have : ε ≤ (ν-(gain d-1))/4 := min_le_left _ _; split <;> linarith
  have htlo : -3 ≤ gain d - e := by unfold e; have : ε ≤ 1 := min_le_right _ _; split <;> linarith
  have hthi : gain d - e ≤ 2 := by linarith
  obtain ⟨c,hc,_,_,_,_,_,_,Q,hQ⟩ := stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁; let a := if d = 0 ∨ δ ≤ 1e-8 then δ else 1e-8
  obtain ⟨B,hB,P,hP⟩ := small h_resolved_two_contact_mass_and_marginal h_triple_contact_pair_moments
    h_conditional_contact_row_second_moment hd' a M c₀ K K' hc₀ hc₁ (by intro h; unfold a; split <;> [ (rename_i h'; exact h'.resolve_left h) ; exact le_rfl ])
  obtain ⟨C,hC,N,hN⟩ : ∃ C > (0:ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → low L β d ≤ ENNReal.ofReal (C * flowLambda L β ^ (gain d - e)) := by
    by_contra! h; have bad (C : ℝ) (hC : 0 < C) (N : ℕ) := h (C+B) (by positivity) (max N (max P (max 1 ⌈c₀⁻¹⌉₊)))
    have fail (C : ℝ) (hC : 0 < C) (N : ℕ) : ∃ L ≥ N, ∃ T, EntryHistory L δ M c₀ K K' T ∧
        ∃ β : ℝ≥0, (β:ℝ≥0∞) < criticalIntensity L ∧ entryS0 L ≤ flowTime L β ∧ flowTime L β ≤ T ∧ ¬ EntryHistory L a M c₀ K K' (flowTime L β) ∧
          ENNReal.ofReal (C * flowLambda L β ^ (gain d - e)) < low L β d := by
      obtain ⟨L,hL,T,H,β,hb,hs,ht,hf⟩ := bad C hC N; obtain ⟨hl,hl'⟩ := Auxiliary242.lambda_le_one (by omega) (by omega) H hb hs ht
      refine ⟨L,by omega,T,H,β,hb,hs,ht,fun ha => hf.not_ge ?_,lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hf⟩
      · refine (hP L (by omega) _ ha β hb hs le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith)) (by positivity) (by positivity)
      · gcongr; linarith
    by_cases ht : d = 0 ∨ δ ≤ 1e-8
    · obtain ⟨L,_,T,H,β,_,_,ht',hn,_⟩ := fail 1 one_pos 0
      rw [show a = δ by simp [a,ht]] at hn
      exact hn ⟨⟨H.1.1,H.1.2.1,H.1.2.2.1,fun b hb hb' hs h => H.1.2.2.2 b hb hb' hs (h.trans ht')⟩,H.2⟩
    rw [show a = 1e-8 by simp [a,ht]] at fail
    by_cases hv : ν ≤ gain d - 1
    · rw [show e = ν/2 by simp [e,hv]] at fail
      apply hOK (fun h => ht (.inl h)) (lt_of_not_ge fun h => ht (.inr h)) hv; intro C hC N
      obtain ⟨P',hP'⟩ := scale δ M c₀ K K' hc₀ hc₁; obtain ⟨L,hL,T,H,β,hb,hs,ht',hn,hf⟩ := fail C hC (max N P')
      refine ⟨L,by omega,T,H,β,hb,hs,ht',hf,hP' L (by omega) T H β hb hs ht',?_⟩; by_contra! hx
      apply hn; refine ⟨⟨by norm_num,by norm_num,H.1.2.2.1,fun b hb hb' hs ht => ?_⟩,H.2⟩
      obtain ⟨h₁,h₂,h₃⟩ := hx b hb hb' hs ht; exact ⟨h₁,h₂,h₃,(H.1.2.2.2 b hb hb' hs (ht.trans ht')).2.2.2⟩
    have hε := heps hv; obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
    have hq' : 1 ≤ ε * q := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hq).le
    obtain ⟨D,hD,R,hR⟩ := poly_n (q+1) (by omega) δ M c₀ K K' hc₀ hc₁; obtain ⟨L,hL,T,H,β,hb,hs,ht',_,hf⟩ := fail (16 + D/c^2) (by positivity) (max Q (max R (max 1 ⌈c₀⁻¹⌉₊)))
    have h1 : 1 ≤ L := by omega
    have hs' : entryS0 L / 2 ≤ flowTime L β := by have : 0 ≤ entryS0 L := sq_nonneg _; linarith
    obtain ⟨hl,hl'⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hb hs ht'
    obtain ⟨_,_,_,hg,_,⟨_,hf',heq,hu,_⟩,_⟩ := (hQ L (by omega) T H).2.2 β hb hs' ht'
    have hp : pair L β (normalizedRate L β) ≤ ENNReal.ofReal (6 * flowLambda L β) :=
      (ENNReal.ofReal_toReal hf'.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (heq.symm.trans_le hu))
    have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
    have hη : eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
      simpa only [Real.toNNReal_coe] using le_self_add.trans (le_self_add.trans (H.1.2.2.2 β β.coe_nonneg hb' hs' ht').2.2.2.1)
    have hj := hR L (by omega) T H β hb hs ht'
    rw [show 2*(q+1)=2*q+2 by omega] at hj
    rw [show gain d - e = 1 - 2*ε by simp [e,hv]; ring] at hf
    refine hf.not_ge ((weighted h1 hb (fun h => ht (.inl h)) hd' q (Real.rpow_pos_of_pos hl ε)
      (Real.rpow_le_one hl.le hl' hε.le)).trans (le_trans ?_ (scale_cut hc hl hl' hD hg hε hq')))
    exact add_le_add (add_le_add (mul_le_mul_right hp _) (mul_le_mul_right (mul_le_mul_right hη _) _)) (mul_le_mul_right hj _)
  obtain ⟨D,hD,R,hD'⟩ := poly_n 2 (by decide) δ M c₀ K K' hc₀ hc₁; obtain ⟨B',hB',N',hN'⟩ := tested_power h_two_seeded_cycle_switching
    h_resolved_two_contact_mass_and_marginal h_fixed_rank_crude_cycle_bound g.E.card (ν-e) (by linarith)
    δ M c₀ K K' hc₀ hc₁ (fun L β A B => test L β d A B)
    hthi hC (show 0 < C + D/c^4 by positivity)
  refine ⟨((g.mult d : ℝ)+1)*B',by positivity,max (max N N') (max R (max Q (max 1 ⌈c₀⁻¹⌉₊))),?_⟩
  intro L hL T H β hb hs ht; have h1 : 1 ≤ L := by omega
  obtain ⟨hb0,_,_⟩ := clock_bound h1 H hb hs ht; have h2 := hN L (by omega) T H β hb hs ht
  obtain ⟨hl,hl'⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hb hs ht
  have hg := ((hQ L (by omega) T H).2.2 β hb (by have : 0 ≤ entryS0 L := sq_nonneg _; linarith) ht).2.2.2.1
  have h4 := hD' L (by omega) T H β hb hs ht
  have hg0 := Auxiliary243.flowG_pos h1 hb; have h4' : ENNReal.ofReal (flowG L β)⁻¹ ^ 3 * pair L β (fun A B => normalizedRate L β A B ^ 4) ≤
      ENNReal.ofReal (D / flowG L β ^ 4) := by
    refine (mul_le_mul_right h4 _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hp := hN' L (by omega) T H β hb hs ht h2 ((high_le_low h1 hb hd').trans
    ((add_le_add h2 h4').trans (add_cost hc hC hD hl hl' htlo hg)))
  rw [show gain d - e - (ν-e) = gain d - ν by ring] at hp
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  have hg := Auxiliary243.flowG_pos h1 hb; have hd0 := flowLambda_pos h1 (NNReal.coe_pos.mpr hb0) (by simpa using hb)
  have hT : 0 < cycleUnitT L β s := by unfold cycleUnitT; positivity
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    ((core_bound g hd h1 hb0 hb).trans (mul_le_mul_right hp _))
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hT.le, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hh
  rw [mul_assoc]; exact hh.trans (by gcongr; linarith)
include h_two_seeded_cycle_switching h_resolved_two_contact_mass_and_marginal h_triple_contact_pair_moments h_fixed_rank_crude_cycle_bound h_conditional_contact_row_second_moment in
/-- Any failure yields a specific higher-degree core with the corresponding unbounded leading moment
ratio. -/
theorem remaining_cases (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j) (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (i j : Fin v) (hij : i ≠ j) (ν : ℝ) (hν : 0 < ν) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (hfail : ¬ (∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → let graph : ContactGraph := ⟨v, s, fun k => (u k, w k), fun _ => false, false⟩
        let total := exposureG L β graph root (markVector [i, j]) (fun _ _ _ _ => 1)
        let bound := fun (ex : ℝ) => C * flowLambda L β ^ ex
        let deg := fun i => (Finset.univ.filter fun k => u k = i ∨ w k = i).card
        let onCycle := fun j => Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
        let away := fun c a b => Relation.ReflTransGen (fun x y => x ≠ c ∧ y ≠ c ∧ ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) a b
        ((∀ k, deg k = 2) → total ≤ bound (1 - ν)) ∧ ((∀ k, onCycle k) → deg i = 3 → deg j = 3 → (∀ k, k ≠ i → k ≠ j → deg k = 2) → total ≤ bound (1 + 1 / 250 - ν)) ∧
        (∀ c, c ≠ i → c ≠ j → deg c = 4 → (∀ k, k ≠ c → deg k = 2) → (∀ k, onCycle k) → ¬ away c i j → total ≤ bound (1 + 1 / 2000 - ν)))) :
    let deg (x) := (univ.filter fun k => u k = x ∨ w k = x).card
    let onC (j) := Relation.ReflTransGen (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
    let away (c) := Relation.ReflTransGen (fun x y => x ≠ c ∧ y ≠ c ∧ ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i j
    let kind (d : ℕ) := (∀ k, onC k) ∧ ((d = 1 ∧ deg i = 3 ∧ deg j = 3 ∧ ∀ k, k ≠ i → k ≠ j → deg k = 2) ∨
      (d = 2 ∧ ∃ c, c ≠ i ∧ c ≠ j ∧ deg c = 4 ∧ (∀ k, k ≠ c → deg k = 2) ∧ ¬ away c))
    s = v+1 ∧ 1e-8 < δ ∧ δ ≤ 1e-5 ∧ ∃ d, kind d ∧ ν ≤ gain d - 1 ∧ outlier d ν δ M c₀ K K' := by
  intro deg onC away kind; by_contra hn
  have ht : (∑ x, deg x) = s * 2 := incidence u w loopless; have useCore {d} (g : Core v s) (hd : g.D.card = 2+d) (hd' : d ≤ 2)
      (he : d ≠ 0 → s = v+1 ∧ kind d) :=
    uniform_core h_two_seeded_cycle_switching h_resolved_two_contact_mass_and_marginal
      h_triple_contact_pair_moments h_fixed_rank_crude_cycle_bound h_conditional_contact_row_second_moment
      g hd hd' ν hν δ M c₀ K K' hc₀ hc₁ (fun hd hδ hv hbad => by
        obtain ⟨_,_,_,H,_⟩ := hbad 1 one_pos 0; exact hn ⟨(he hd).1,hδ,H.1.2.1,d,(he hd).2,hv,hbad⟩)
  have cut := cut_bound u w loopless connected
  by_cases h : ∀ x, deg x = 2
  · simp [h] at ht
    obtain ⟨g,hd,he⟩ := make_core (d := 0) u w i j i hij hij loopless (by decide) (by simp)
      (by simp [hij]; omega) (h i) (fun f => cut (Or.inl h) f i) (by simp)
    obtain ⟨C,hC,P,hP⟩ := useCore g hd (by decide) (by simp)
    refine hfail ⟨C,hC,P,fun L hL T H β hb hs ht => ⟨fun _ => ?_,?_,?_⟩⟩
    · dsimp only; rw [expose g.r,he]; simpa [gain] using hP L hL T H β hb hs ht
    · intro _ hi; exact absurd hi (by change deg i ≠ 3; rw [h]; decide)
    · intro c _ _ hc; exact absurd hc (by change deg c ≠ 4; rw [h]; decide)
  by_cases hθ : (∀ k, onC k) ∧ deg i = 3 ∧ deg j = 3 ∧ ∀ k, k ≠ i → k ≠ j → deg k = 2
  · obtain ⟨hon,hi,hj,hk⟩ := hθ
    have hdg (x) : deg x = 2 + (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
      split_ifs with a b b
      · exact (hij (a.symm.trans b)).elim
      · simpa [a] using hi
      · simpa [b] using hj
      · exact hk x a b
    simp only [hdg,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ, Fintype.card_fin,smul_eq_mul] at ht
    obtain ⟨g,hd,he⟩ := make_core (d := 1) u w i j i hij hij loopless (by decide) (by simp)
      (by simp [hij]; omega) hi (fun f => cut (Or.inr hon) f i) (by simp)
    obtain ⟨C,hC,P,hP⟩ := useCore g hd (by decide) (fun _ => ⟨by omega,hon,Or.inl ⟨rfl,hi,hj,hk⟩⟩)
    refine hfail ⟨C,hC,P,fun L hL T H β hb hs ht => ⟨fun e => (h e).elim,?_,?_⟩⟩
    · intro _ _ _ _; dsimp only; rw [expose g.r,he]; simpa [gain] using hP L hL T H β hb hs ht
    · intro c hci _ _ hr; exact absurd (hr i hci.symm) (by change deg i ≠ 2; omega)
  by_cases h8 : ∃ c, c ≠ i ∧ c ≠ j ∧ deg c = 4 ∧ (∀ k, k ≠ c → deg k = 2) ∧ (∀ k, onC k) ∧ ¬ away c
  · obtain ⟨c,hi,hj,hc,hk,hon,hsep⟩ := h8
    have hdg (x) : deg x = 2 + (if x = c then 2 else 0) := by
      split_ifs with a <;> [exact a.symm ▸ hc; exact hk x a]
    simp only [hdg,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ, Fintype.card_fin,smul_eq_mul] at ht
    obtain ⟨g,hd,he⟩ := make_core (d := 2) u w i j c hij hj loopless (by decide) (by simp [hi])
      (by simp [hi,hj,hij]; omega) hc (fun f => cut (Or.inr hon) f c) (fun _ => hsep)
    obtain ⟨C,hC,P,hP⟩ := useCore g hd (by decide) (fun _ => ⟨by omega,hon,Or.inr ⟨rfl,c,hi,hj,hc,hk,hsep⟩⟩)
    refine hfail ⟨C,hC,P,fun L hL T H β hb hs ht => ⟨fun e => (h e).elim, fun e a b r => (hθ ⟨e,a,b,r⟩).elim,?_⟩⟩
    intro _ _ _ _ _ _ _; dsimp only; rw [expose g.r,he]; exact hP L hL T H β hb hs ht
  exact hfail ⟨1,one_pos,0,fun _ _ _ _ _ _ _ _ => ⟨fun e => (h e).elim,fun e a b r => (hθ ⟨e,a,b,r⟩).elim, fun c a b d f e n => (h8 ⟨c,a,b,d,f,e,n⟩).elim⟩⟩
end
end Auxiliary2974.MinimalCycleGraphMasses
end Z6
end
