module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.StoppedGrowthLowerBound
import all Z6.Proofs.JoiningPairRateMoment
import Z6.Assembly.DeficitPositivity
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentity
import all Z6.Proofs.AttachmentDeletionCovarianceIdentity
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Assembly.ExteriorDeletionLossNonneg
public import Z6.Foundations.CovarianceSign
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.LastVisitPairDeletionBound
public import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import all Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# Uniform bounds on the deficit path errors
The scalar clocks separate the unrestricted residual from the deletion loss. The supplied majorant
combines them. The difference is controlled by first-moment domain changes and one capped
second-moment pair test. The last estimate records the normalized moment cost.
-/
public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
namespace Auxiliary1100
noncomputable section
variable {L : ℕ} {β : ℝ≥0}
abbrev loss (L : ℕ) (β : ℝ≥0) (F B : Shape) (m : ℕ+) := |(attachMoment L β B m).toReal - (offAttachMoment L β F B m).toReal|
abbrev extra (L : ℕ) (β : ℝ≥0) (F : Shape) (m : ℕ+) (B : Shape) (v : Site) := 2 * loss L β F B 1 * momentDeletionIncrement L β F B m v
abbrev extra₂ (L : ℕ) (β : ℝ≥0) (F B : Shape) (v : Site) :=
  (2 * B.card * (2 * loss L β F B 1) + 2 * loss L β F B 2) * momentDeletionIncrement L β F B 1 v
abbrev gapH (L : ℕ) (β : ℝ≥0) (F : Shape) := roots L β F (extra L β F 1) (extra L β F 1)
abbrev gapM (L : ℕ) (β : ℝ≥0) (F : Shape) (x y : Site) := (F.card : ℝ≥0∞) * gapH L β F x y + roots L β F (extra L β F 2) (extra₂ L β F) x y
theorem cancel (x y a : ℝ) : ‖|x - a| + x - y‖ ≤ |y - a| + 2 * |x - y| := by
  rw [Real.norm_eq_abs]
  have he : |x - a| ≤ |x - y| + |y - a| := abs_sub_le x y a
  apply abs_le.mpr
  constructor
  · linarith [abs_nonneg (x-a), abs_nonneg (y-a), abs_nonneg (x-y), neg_le_abs (x-y)]
  · linarith [le_abs_self (x-y)]
theorem left_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (F B : Shape) (m : ℕ+) (v : Site) :
    ‖left L β F m B v‖ₑ ≤ rr L β m F v B + ‖extra L β F m B v‖ₑ := by
  rw [left, extra, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul,
    Real.norm_of_nonneg (ink_pos hb ..), Real.norm_of_nonneg (show 0 ≤ 2 * loss L β F B 1 by unfold loss; positivity), rr,
    ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (ink_pos hb ..))
      (mul_nonneg (by unfold loss; positivity) (ink_pos hb ..)), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (cancel ..) (ink_pos hb ..))
theorem right_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (F B : Shape) (v : Site) :
    ‖right L β F B v‖ₑ ≤ ss L β F v B + ‖extra₂ L β F B v‖ₑ := by
  have hs : ‖clockSigmaTwo L β F B‖ ≤ S L β F B + 2 * loss L β F B 2 := by
    rw [clockSigmaTwo, volumeMoment_two, volumeSecondMoment_toReal_eq hb, ← mul_assoc]
    exact cancel ..
  have h : ‖clockSigmaOne L β F B‖ ≤ R L β F B + 2 * loss L β F B 1 := cancel ..
  have hv := ink_pos hb F B 1 v
  rw [right, extra₂, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul,
    Real.norm_of_nonneg hv, Real.norm_of_nonneg (show 0 ≤ 2 * B.card * (2 * loss L β F B 1) +
      2 * loss L β F B 2 by unfold loss; positivity), ss,
    ← ENNReal.ofReal_add (by unfold R S; positivity) (by unfold loss; positivity), ← add_mul]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hv
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) hs).trans_eq ?_
  ring
theorem root_split (F : Shape) (x : Site) {f g h : Shape → ℝ≥0∞} (hle : ∀ B, f B ≤ g B + h B) :
    root L β F x f ≤ root L β F x g + root L β F x h := by
  have hm : Measurable fun ω => finLift g (clusterOff F ω x) :=
    (Auxiliary59.measurable_finLift_ennreal g).comp (Auxiliary47.measurable_clusterOff' F x)
  rw [root, root, root, ← lintegral_add_left hm]
  apply lintegral_mono
  intro ω
  simp only [finLift]
  split
  · exact hle _
  · simp
theorem splitH (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape) (x y : Site) :
    seedH L β F x y ≤ hcost L β 0 (n := 1) (fun _ => F) x y + gapH L β F x y := by
  have hu : pathUnion (fun _ : Fin 1 => F) = F := by simp [pathUnion, Finset.univ_unique]
  simp only [seedH,hcost,hu,neg_zero,h_zero hL hb,d_zero hL hb, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,gapH,roots]
  have hx := root_split (L := L) (β := β) F x (fun B => left_bound hb F B 1 y)
  have hy := root_split (L := L) (β := β) F y (fun B => left_bound hb F B 1 x)
  refine (add_le_add_left (add_le_add hx hy) _).trans ?_
  rw [add_add_add_comm, add_right_comm]
  exact add_le_add_left (add_le_add_left le_self_add _) _
theorem splitM (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape) (x y : Site) :
    seedM L β F x y ≤ acost L β (0 : Fin 1) (fun _ => F) x y +
      kcost L β (n := 1) (fun _ => F) x y + gapM L β F x y := by
  have hu : pathUnion (fun _ : Fin 1 => F) = F := by simp [pathUnion, Finset.univ_unique]
  have ho : otherClustersUnion (fun _ : Fin 1 => F) 0 = ∅ := by
    ext z
    simp [otherClustersUnion, show ∀ j : Fin 1, j = 0 from fun _ => Subsingleton.elim ..]
  have hx := root_split (L := L) (β := β) F x (fun B => left_bound hb F B 1 y)
  have hy := root_split (L := L) (β := β) F y (fun B => left_bound hb F B 1 x)
  have hx' := root_split (L := L) (β := β) F x (fun B => left_bound hb F B 2 y)
  have hy' := root_split (L := L) (β := β) F y (fun B => right_bound hb F B x)
  simp only [seedM,seedH,gapM,gapH,roots,off_add,acost,kcost,hu,ho,cost,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have hc : chords L (n := 1) (fun _ => F) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    exact (ne_of_lt (Finset.mem_filter.mp hj).2 (Subsingleton.elim i j)).elim
  have hreg (f : Shape → ℝ≥0∞) :
      (∫⁻ ω, ∑' B : clustersOff (pathUnion fun _ : Fin 1 => F) ω,
        mergeRate L F B.val * finLift f B.val ∂percolationMeasure L β) = off L β F f :=
    congrArg (fun D => ∫⁻ ω, ∑' B : clustersOff D ω,
        mergeRate L F B.val * finLift f B.val ∂percolationMeasure L β) hu
  rw [hc, zero_mul, zero_mul, add_zero, add_zero, hreg]
  refine (add_le_add (mul_le_mul_right (add_le_add_left (add_le_add hx hy) _) _)
    (add_le_add_right (add_le_add hx' hy') _)).trans_eq ?_
  simp only [diff, show ((1 : ℕ+) : ℕ) = 1 from rfl, show ((2 : ℕ+) : ℕ) = 2 from rfl]
  ring
theorem avg_add (f g : Shape → Test) : avg L β (fun F x y => f F x y + g F x y) = avg L β f + avg L β g := by
  let t (f : Shape → Test) (F : Shape) := ∑ b ∈ F, ∑ c ∈ F, ct L F b c (f F)
  have hm : Measurable fun ω => finLift (t f) (cluster ω 0) / vol ω :=
    ((Auxiliary59.measurable_finLift_ennreal _).comp (Bridge.measurable_cluster 0)).div measurable_encard_cluster
  change _ = (∫⁻ ω, finLift (t f) (cluster ω 0) / vol ω ∂percolationMeasure L β) + _
  rw [avg, avg, rootBracket, rootBracket, ← lintegral_add_left hm]
  exact lintegral_congr fun ω => by
    simp only [finLift, t,vol,ct_add,Finset.sum_add_distrib]
    split <;> simp [ENNReal.add_div]
theorem avg_mono {f g : Shape → Test} (h : ∀ F x y, f F x y ≤ g F x y) : avg L β f ≤ avg L β g := by
  apply lintegral_mono
  intro ω
  apply ENNReal.div_le_div_right
  simp only [finLift]
  split
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => tsum_le_tsum fun _ =>
      tsum_le_tsum fun _ => mul_le_mul_right (h ..) _
  · exact le_rfl
theorem rho_bounds (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ‖clockRhoH L β‖ₑ ≤ path L β (n := 1) (hcost L β 0) + avg L β (gapH L β) ∧
    ‖clockRhoM L β‖ₑ ≤ path L β (acost L β (0 : Fin 1)) + path L β (n := 1) (kcost L β) +
      avg L β (gapM L β) := by
  rw [path_one, path_one, path_one, ← avg_add, ← avg_add, ← avg_add]
  exact ⟨(avg_le seedH_le).trans (avg_mono (splitH hL hb)),
    (avg_le (fun F => seedM_le F hL hb)).trans (avg_mono (splitM hb))⟩
abbrev err (L : ℕ) (β : ℝ≥0) :=
  let a := gx L β * cycleUnitU L β 2
  avg L β (gapH L β) / ENNReal.ofReal a + avg L β (gapM L β) / ENNReal.ofReal (a * zetaReal L β)
theorem clock_split (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) {b : ℝ} (hm : major L β (0 : Fin 1) 0 b) :
    ENNReal.ofReal (clockRhoH L β / (gx L β * cycleUnitU L β 2) +
      clockRhoM L β / (gx L β * cycleUnitU L β 2 * zetaReal L β)) ≤ ENNReal.ofReal b + err L β := by
  have hu : 0 < cycleUnitU L β 2 :=
    mul_pos (mul_pos (chiReal_pos (by simpa using hb)) (pow_pos (gpos hL hb) _)) hl
  have ha := mul_pos (gpos hL hb) hu
  obtain ⟨h,k⟩ := rho_bounds hL hb
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_div_of_pos (mul_pos ha (zpos hb))]
  have he (x : ℝ) : ENNReal.ofReal x ≤ ‖x‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  refine (add_le_add (ENNReal.div_le_div_right ((he _).trans h) _)
    (ENNReal.div_le_div_right ((he _).trans k) _)).trans ?_
  simp only [ENNReal.add_div]
  refine le_trans ?_ (add_le_add_left hm _)
  dsimp only [err]
  exact le_of_eq (by ac_rfl)
abbrev contracted (L : ℕ) (F : Shape) (g : Test) := ∑ b ∈ F, ∑ c ∈ F, ct L F b c g
theorem contract (L : ℕ) (F : Shape) (g : Test) :
    contracted L F g = ∑' x : Out F, ∑' y : Out F, J L F x * J L F y * g x y := by
  simp only [contracted, ct, ← Auxiliary271.tsum_fsum]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  simp only [J, attachWeight, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Bridge.interaction_nonneg _ _), Finset.sum_mul, Finset.mul_sum,
    ENNReal.ofReal_mul (Bridge.interaction_nonneg ..)]
  rw [Finset.sum_comm]
theorem contract_swap (L : ℕ) (F : Shape) (g : Test) :
    contracted L F (fun x y => g y x) = contracted L F g := by
  rw [contract,contract,tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => by rw [mul_comm (J ..)]
theorem loss_all (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F B : Shape) (m : ℕ+) :
    ENNReal.ofReal (loss L β B F m) = ∑' x, J L F x * (offMoment L β F m x - offMoment L β (F ∪ B) m x) := by
  have hsub (D : Shape) : (∑' x : Out D, J L F x * offMoment L β D m x) = ∑' x, J L F x * offMoment L β D m x :=
    tsum_subtype_eq_of_support_subset (s := {x | x ∉ D})
      (f := fun x => J L F x * offMoment L β D m x) (fun x hx h => hx (by simp [offMoment_of_mem L β h m.ne_zero]))
  have hp : 0 ≤ contactLossNum L β m F B := tsum_nonneg fun x =>
    mul_nonneg (attachWeight_nonneg ..) (ink_pos hb F B m x)
  unfold loss attachMoment offAttachMoment
  rw [Finset.union_comm B F, hsub F, hsub (F ∪ B), ← Auxiliary415.contactLossNum_eq hL β F B m.ne_zero
    (volumeMoment_lt_top hb _), abs_of_nonneg hp, ← Auxiliary274.ell_eq hL hb _ m.ne_zero]
theorem loss_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F B : Shape) (m : ℕ+) :
    ENNReal.ofReal (loss L β B F m) = ∑' y : Out F, J L F y *
      ENNReal.ofReal (momentDeletionIncrement L β F B m y) := by
  rw [loss_all hL hb]
  have he (x : Site) : ENNReal.ofReal (momentDeletionIncrement L β F B m x) =
      offMoment L β F m x - offMoment L β (F ∪ B) m x := by
    rw [momentDeletionIncrement, ← ENNReal.toReal_sub_of_le (Auxiliary558.offMoment_union_le ..)
      (Auxiliary47.offMoment_lt_top hb F m x).ne, ENNReal.ofReal_toReal (ne_top_of_le_ne_top
        (Auxiliary47.offMoment_lt_top hb F m x).ne tsub_le_self)]
  simp_rw [he]
  symm
  exact tsum_subtype_eq_of_support_subset (s := {x | x ∉ F})
    (f := fun x => J L F x * (offMoment L β F m x - offMoment L β (F ∪ B) m x))
    (fun x hx h => hx (by simp [offMoment_of_mem L β h m.ne_zero]))
theorem directed (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape) (m : ℕ+) (f : Shape → ℝ) :
    contracted L F (fun x y => root L β F x fun B =>
      ‖f B * momentDeletionIncrement L β F B m y‖ₑ) =
      off L β F (fun B => ‖f B‖ₑ * ENNReal.ofReal (loss L β B F m)) := by
  rw [contract, off, Auxiliary270.lintegral_weighted_cluster_sum hb]
  refine tsum_congr fun x => ?_
  simp only [root,clusterOff_of_notMem x.property, Auxiliary270.lintegral_finLift_cluster hb F x,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun B => ?_
  rw [loss_eq hL hb]
  simp only [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by
    rw [eNorm_mul, ← ofReal_norm (momentDeletionIncrement ..), Real.norm_of_nonneg (ink_pos hb ..)]
    unfold J
    ring
abbrev e (L : ℕ) (β : ℝ≥0) (m : ℕ+) (F B : Shape) := ENNReal.ofReal (loss L β B F m)
abbrev pairH (L : ℕ) (β : ℝ≥0) (F B : Shape) := 4 * e L β 1 B F * e L β 1 F B
abbrev pairM (L : ℕ) (β : ℝ≥0) (F B : Shape) :=
  (F.card + B.card : ℝ≥0∞) * pairH L β F B + 2 * e L β 1 B F * e L β 2 F B + 2 * e L β 2 B F * e L β 1 F B
abbrev pairs (L : ℕ) (β : ℝ≥0) (f : Shape → Shape → ℝ≥0∞) := rootBracket L β fun _ => finLift fun F => off L β F (f F)
theorem pair_form (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape) :
    contracted L F (gapH L β F) = off L β F (pairH L β F) ∧
    contracted L F (gapM L β F) = off L β F (pairM L β F) := by
  have ha (f g : Test) : contracted L F (fun x y => f x y + g x y) =
      contracted L F f + contracted L F g := by simp [contracted, ct_add, Finset.sum_add_distrib]
  have hm (f : Test) : contracted L F (fun x y => F.card * f x y) =
      F.card * contracted L F f := by simp [contracted, ct_mul, Finset.mul_sum]
  have hv (g : Shape → ℝ≥0∞) : F.card * off L β F g = off L β F (fun B => F.card * g B) := by
    unfold off
    rw [Auxiliary270.lintegral_weighted_cluster_sum hb, Auxiliary270.lintegral_weighted_cluster_sum hb]
    simp only [← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
  have hr (m : ℕ+) (f g : Shape → ℝ) :
      contracted L F (roots L β F
        (fun B v => f B * momentDeletionIncrement L β F B m v)
        (fun B v => g B * momentDeletionIncrement L β F B 1 v)) =
      off L β F (fun B => ‖f B‖ₑ * e L β m F B + ‖g B‖ₑ * e L β 1 F B) := by
    unfold roots
    rw [ha, off_add, directed hL hb F m f, ← directed hL hb F 1 g]
    exact congrArg (_ + ·) (contract_swap L F _)
  have h : contracted L F (gapH L β F) = off L β F (pairH L β F) := by
    unfold gapH extra
    rw [hr 1 (fun B => 2 * loss L β F B 1) (fun B => 2 * loss L β F B 1)]
    congr 1
    funext B
    simp only [pairH, e, ← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ 2 * loss L β F B 1
      by unfold loss; positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    ring
  refine ⟨h,?_⟩
  unfold gapM extra extra₂
  rw [ha, hm, h, hv, hr 2 (fun B => 2 * loss L β F B 1)
    (fun B => 2 * B.card * (2 * loss L β F B 1) + 2 * loss L β F B 2), ← off_add]
  congr 1
  funext B
  simp only [pairM,pairH,e,← ofReal_norm,loss]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * B.card)]
  ring
abbrev pairSum (L : ℕ) (β : ℝ≥0) (f : Shape → Shape → ℝ≥0∞) :=
  rootBracket L β fun ω A =>
    ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C * finLift (fun a => finLift (f a) C) A
theorem pairs_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Shape → Shape → ℝ≥0∞) :
    pairs L β f = pairSum L β f := by
  let Φ (C A : Set Site) := mergeRate L A C * finLift (fun a => finLift (f a) C) A /
    (A.encard : ℝ≥0∞)
  have hz (C A : Set Site) (hC : ¬C.Finite) : Φ C A = 0 := by simp [Φ, finLift, hC]
  unfold pairs rootBracket
  rw [lintegral_comp_cluster_eq_tsum hb (fun A => finLift (fun F => off L β F (f F)) A /
    (A.encard : ℝ≥0∞))]
  refine Eq.trans ?_ (Eq.trans (Auxiliary227.lintegral_pairs_eq_tsum hb Φ hz).symm ?_)
  · refine tsum_congr fun F => ?_
    rw [finLift_coe, off, ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ (off_meas F L _)]
    simp only [Φ, finLift_coe, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
  · exact lintegral_congr fun ω => by simp only [Φ, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
theorem e_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Shape) (ha : A.Nonempty) (m : ℕ+) (p : ℝ) (hp : 0 < p)
    (hm : flowG L β * (volumeMoment L β m).toReal = gx L β * p) :
    e L β m A B = D L β m A B * (ENNReal.ofReal (gx L β) * ENNReal.ofReal p * A.card) := by
  have hg := gpos hL hb
  have hn := Finset.card_pos.mpr ha
  rw [D, finLift_coe, finLift_coe, hm, ENNReal.ofReal_mul (mul_pos hg hp).le,
    ENNReal.ofReal_mul hg.le, ENNReal.ofReal_natCast, ENNReal.div_mul_cancel
      (by positivity) (by finiteness), e, loss_all hL hb]
theorem scale_pair (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Shape → Shape → ℝ≥0∞)
    (g : Set Site → Set Site → ℝ≥0∞) (t : ℝ≥0∞) (ht : t ≠ ⊤)
    (h : ∀ A B : Shape, A.Nonempty → B.Nonempty → f A B = t * (A.card * B.card * g A B)) :
    pairSum L β f = t * Auxiliary276.Ebr L β g := by
  unfold pairSum Auxiliary276.Ebr rootBracket
  rw [← lintegral_const_mul' _ _ ht]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hf
  simp only [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  obtain ⟨x,hx⟩ := B.property.1
  obtain ⟨A,ha⟩ := (hf 0).exists_finset_coe
  obtain ⟨C,hc⟩ := (hf x).exists_finset_coe
  have na : A.Nonempty := ⟨0,show 0 ∈ (A : Set Site) by rw [ha]; exact mem_cluster_self ..⟩
  have nc : C.Nonempty := ⟨x,show x ∈ (C : Set Site) by rw [hc]; exact mem_cluster_self ..⟩
  rw [← hx, ← ha, ← hc, finLift_coe, finLift_coe, h _ _ na nc]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  ac_rfl
abbrev lossFin (L : ℕ) (β : ℝ≥0) (F : Shape) (m : ℕ) (B : Shape) := ∑' x, J L F x * (offMoment L β F m x - offMoment L β (F ∪ B) m x)
abbrev diagonal (L : ℕ) (β : ℝ≥0) (F : Shape) (f : Shape → ℝ≥0∞) (p : ℕ) := ∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C ^ 2 *
    finLift f C * ((C : Set Site).encard : ℝ≥0∞) ^ p ∂percolationMeasure L β
abbrev product (L : ℕ) (β : ℝ≥0) (F : Shape) (f : Shape → ℝ≥0∞) (m : ℕ) := ∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C *
    finLift f C * finLift (lossFin L β F m) C ∂percolationMeasure L β
abbrev costD (L : ℕ) (β : ℝ≥0) (F : Shape) (m n : ℕ) (x y : Site) :=
  off L β F fun B => ENNReal.ofReal |offDeficit L β F m n x y - offDeficit L β (F ∪ B) m n x y|
theorem loss_mono (L : ℕ) (β : ℝ≥0) (F : Shape) (m : ℕ) : Monotone (lossFin L β F m) := by
  intro A B h
  refine tsum_le_tsum fun x => mul_le_mul_right (tsub_le_tsub_left ?_ _) _
  exact Auxiliary274.offMoment_anti (Finset.union_subset_union (Finset.Subset.refl _) h) _ _
theorem harris (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape) (q : Shape → ℝ≥0∞) (hq : Monotone q) (ht : ∀ B, q B ≠ ⊤)
    (p : ℕ) (hp : 1 ≤ p) : product L β F q p ≤ diagonal L β F q p := by
  by_cases hd : diagonal L β F q p = ⊤
  · exact le_top.trans_eq hd.symm
  obtain ⟨hi,_,_,hl,heq⟩ := attachment_deletion_covariance_identity_of_inputs @cluster_conditioning_indep
    @exterior_deletion_loss_nonneg hL hb F p hp (finLift q) (lt_top_iff_ne_top.mpr hd)
  apply (ENNReal.toReal_le_toReal hl.ne hd).mp
  refine heq.trans_le (sub_le_self _ (tsum_nonneg fun u => tsum_nonneg fun v =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg ..) (attachWeight_nonneg ..)) ?_))
  let f (B : Set Site) := if B.Finite then finLift q B else ⊤
  have hf : Monotone f := by
    intro A B h
    by_cases hb' : B.Finite
    · have ha := hb'.subset h
      simp only [f, ite_eq_left ha, ite_eq_left hb', finLift, dite_eq_left ha, dite_eq_left hb']
      exact hq (by simpa using h)
    · simp [f, hb']
  have hmeas : Measurable f :=
    Measurable.ite Set.Countable.ofPred_finite.measurableSet (Auxiliary59.measurable_finLift_ennreal _) measurable_const
  have he (B : Set Site) : (f B).toReal = (finLift q B).toReal := by
    by_cases h : B.Finite <;> simp [f,finLift,h]
  have fin (g : Ω → ℝ≥0∞) (hg : ∀ᵐ ω ∂percolationMeasure L β, g ω ≠ ⊤)
      (hi : Integrable (fun ω => (g ω).toReal) (percolationMeasure L β)) :
      ∫⁻ ω, g ω ∂percolationMeasure L β ≠ ⊤ := by
    rw [lintegral_congr_ae (hg.mono fun _ h => (ENNReal.ofReal_toReal h).symm)]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).mp hi.2).ne
  have hX : ∀ᵐ ω ∂percolationMeasure L β, f (cluster (closeAt F ω) u) ≠ ⊤ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω h
    have hu := (h u).subset (cluster_mono (Auxiliary227.closeAt_le F ω) u)
    simp only [f,ite_eq_left hu,finLift,dite_eq_left hu]
    exact ht _
  have hY := (Auxiliary47.offMoment_lt_top hb F p v).ne
  rw [offMoment] at hY
  simp_rw [clusterOff_of_notMem v.property.1] at hY
  have hcov := covOff_nonneg L β F p hf hmeas u v (fin _ hX (by simpa only [he] using (hi u v).1)) hY
    (fin _ (by
      filter_upwards [hX,Auxiliary45.ae_all_clusters_finite hb] with ω h h'
      have hv := (h' v).subset (cluster_mono (Auxiliary227.closeAt_le F ω) v)
      exact ENNReal.mul_ne_top h (ENNReal.pow_ne_top (by simpa using hv)))
      (by simpa only [he, ENNReal.toReal_mul, ENNReal.toReal_pow] using (hi u v).2.2))
  unfold covOff at hcov ⊢
  simp_rw [he] at hcov
  exact hcov
theorem domain_norm (F : Shape) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ENNReal.ofReal (F18.mergerError L β F fun B => ∑' x, ∑' y,
      attachWeight L F x * attachWeight L F y * (offDeficit L β F m n x y - offDeficit L β (F ∪ B) m n x y)) ≤
      contracted L F (costD L β F m n) := by
  let q (B : Shape) (x y : Site) := offDeficit L β F m n x y - offDeficit L β (F ∪ B) m n x y
  let G (x y : Site) (ω : Ω) := ∑' B : clustersOff F ω, mergeRate L F B *
    finLift (fun S => ENNReal.ofReal |q S x y|) B
  let K (x y : Out F) := J L F x * J L F y
  have h (x y : Out F) : Measurable fun ω => K x y * G x y ω := measurable_const.mul (off_meas F L _)
  have he : contracted L F (costD L β F m n) =
      ∫⁻ ω, ∑' x : Out F, ∑' y : Out F, K x y * G x y ω ∂percolationMeasure L β := by
    rw [contract, lintegral_tsum (fun x => (Measurable.tsum (h x)).aemeasurable)]
    refine tsum_congr fun x => ?_
    rw [lintegral_tsum (fun y => (h x y).aemeasurable)]
    exact tsum_congr fun y => (lintegral_const_mul _ (off_meas F L _)).symm
  have hn (x : ℝ) : ENNReal.ofReal x ≤ ‖x‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [he]
  refine (hn _).trans ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω =>
    eNorm_tsum_le_tsum_eNorm.trans ?_))
  simp only [G, ← ENNReal.tsum_mul_left]
  conv_rhs =>
    arg 1; ext x; rw [tsum_comm]
  rw [tsum_comm (ι' := ↥(clustersOff F ω))]
  refine tsum_le_tsum fun B => ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  generalize B.val = D
  by_cases hd : D.Finite
  · obtain ⟨B,rfl⟩ := hd.exists_finset_coe
    simp only [finLift_coe]
    let r (x y : Site) := attachWeight L F x * attachWeight L F y * q B x y
    have hz (x y : Site) (h : x ∈ F ∨ y ∈ F) : r x y = 0 := by
      have hm' : m ≠ 0 := by omega
      have hn' : n ≠ 0 := by omega
      simp [r,q,Auxiliary555.offDeficit_eq_zero hm' hn' h, Auxiliary555.offDeficit_eq_zero hm' hn'
        (h.imp (Finset.mem_union_left _) (Finset.mem_union_left _))]
    have hz' (x : Site) : (∑' y : Out F, r x y) = ∑' y, r x y :=
      tsum_subtype_eq_of_support_subset (s := {y | y ∉ F}) (f := r x)
        (fun y hy h => hy (hz x y (.inr h)))
    have hx : (∑' x : Out F, ∑' y : Out F, r x y) = ∑' x, ∑' y, r x y := by
      simp_rw [hz']
      exact tsum_subtype_eq_of_support_subset (s := {x | x ∉ F}) (f := fun x => ∑' y, r x y)
        (fun x hx h => hx (by simp [fun y => hz x y (.inl h)]))
    change ENNReal.ofReal _ * ‖∑' x, ∑' y, r x y‖ₑ ≤ _
    rw [← hx]
    refine (mul_le_mul' ENNReal.ofReal_toReal_le (eNorm_tsum_le_tsum_eNorm.trans
      (tsum_le_tsum fun x => eNorm_tsum_le_tsum_eNorm))).trans_eq ?_
    simp only [← ENNReal.tsum_mul_left, r, eNorm_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (attachWeight_nonneg ..), J, K]
    exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
  · simp [finLift,hd]
theorem diag_le_cost (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    diagonal L β F (lossFin L β F m) n ≤ contracted L F (costD L β F m n) := by
  obtain ⟨_,_,_,hd,_,he⟩ := two_root_attachment_deficit_deletion_identity_of_inputs
    @cluster_conditioning_indep @deficit_positivity @exterior_deletion_loss_nonneg hL hb F m n hm hn
  let fm := lossFin L β F m
  let fn := lossFin L β F n
  have hdia : (∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C ^ 2 *
      (((C : Set Site).encard : ℝ≥0∞) ^ m * finLift fn C + ((C : Set Site).encard : ℝ≥0∞) ^ n * finLift fm C)
      ∂percolationMeasure L β) = diagonal L β F fn m + diagonal L β F fm n := by
    have hh := Auxiliary45.measurable_tsum_clustersOff F (fun C =>
      mergeRate L F C ^ 2 * finLift fn C * (C.encard : ℝ≥0∞) ^ m)
      (by intro C hc; simp [finLift,hc])
    rw [diagonal,diagonal,← lintegral_add_left hh]
    exact lintegral_congr fun ω => by
      rw [← tsum_add]
      exact tsum_congr fun C => by ring
  have hprod : (∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C * finLift fm C * finLift fn C
      ∂percolationMeasure L β) = product L β F fn m := by
    exact lintegral_congr fun _ => tsum_congr fun _ => mul_right_comm ..
  dsimp only at hd he
  rw [hdia, ENNReal.add_lt_top] at hd
  rw [hdia, hprod, ENNReal.toReal_add hd.1.ne hd.2.ne] at he
  have hsq := ENNReal.toReal_mono hd.1.ne (harris hL hb F fn (loss_mono ..) (fun B =>
    ne_top_of_le_ne_top (attach_sum_ne_top hL hb F n (by omega))
      (tsum_le_tsum fun _ => mul_le_mul_right tsub_le_self _)) m hm)
  have hl := he.ge.trans' (show (diagonal L β F fm n).toReal ≤
      (diagonal L β F fn m).toReal + (diagonal L β F fm n).toReal - (product L β F fn m).toReal
      by linarith)
  have hs' := ENNReal.ofReal_le_ofReal hl
  rw [ENNReal.ofReal_toReal hd.2.ne] at hs'
  exact hs'.trans (domain_norm F m n hm hn)
abbrev mark (c s : ℝ≥0∞) (A B : Shape) := c + s * (A.card + B.card)
abbrev cardLoss (L : ℕ) (β : ℝ≥0) (F : Shape) (c s : ℝ≥0∞) (B : Shape) := mark c s F B * lossFin L β F 1 B
theorem weighted (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape)
    (c s : ℝ≥0∞) (hc : c ≠ ⊤) (hs : s ≠ ⊤) :
    off L β F (fun B => mark c s F B * e L β 1 F B ^ 2) ≤
      (c + s * F.card) * contracted L F (costD L β F 1 1) + s * contracted L F (costD L β F 1 2) := by
  let f := cardLoss L β F c s
  let g := lossFin L β F 1
  have hf : Monotone f := fun A B h => mul_le_mul'
    (add_le_add_right (mul_le_mul_right (add_le_add_right (Nat.cast_le.mpr
      (Finset.card_le_card h)) _) _) _) (loss_mono L β F 1 h)
  have he (B : Shape) : e L β 1 F B = g B := loss_all hL hb F B 1
  have ht (B : Shape) : f B ≠ ⊤ := by
    change mark c s F B * g B ≠ ⊤
    rw [← he]; unfold mark e; finiteness
  have hq : off L β F (fun B => mark c s F B * e L β 1 F B ^ 2) = product L β F f 1 := by
    refine lintegral_congr fun ω => tsum_congr fun B => ?_
    generalize B.val = K
    by_cases hk : K.Finite
    · obtain ⟨C,rfl⟩ := hk.exists_finset_coe
      rw [finLift_coe,finLift_coe,finLift_coe,he]; unfold g f cardLoss; ring
    · simp [finLift,hk]
  rw [hq]
  refine (harris hL hb F f hf ht 1 le_rfl).trans ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_right (diag_le_cost hL hb F 1 1 le_rfl le_rfl) _)
    (mul_le_mul_right (diag_le_cost hL hb F 1 2 le_rfl (by decide)) _))
  have hh := Auxiliary45.measurable_tsum_clustersOff F (fun C =>
      mergeRate L F C ^ 2 * finLift g C * (C.encard : ℝ≥0∞) ^ 1)
      (by intro C h; simp [finLift,h])
  unfold diagonal
  rw [← lintegral_const_mul' _ _ (show c + s * F.card ≠ ⊤ by finiteness),
    ← lintegral_const_mul' _ _ hs, ← lintegral_add_left (hh.const_mul (c + s * F.card))]
  refine le_of_eq (lintegral_congr fun ω => ?_)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun B => ?_
  generalize B.val = K
  by_cases hk : K.Finite
  · obtain ⟨C,rfl⟩ := hk.exists_finset_coe
    simp only [finLift_coe, f,cardLoss, mark,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]
    ring
  · simp [finLift,hk]
theorem opposite (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (c s : ℝ≥0∞) :
    pairSum L β (fun A B => mark c s A B * (e L β 1 B A * e L β 1 A B)) ≤
      pairSum L β (fun A B => mark c s A B * e L β 1 A B ^ 2) := by
  let g := flowG L β * (volumeMoment L β 1).toReal
  let f (A B : Shape) := lossFin L β A 1 B / ENNReal.ofReal (g * A.card)
  let w (A B : Set Site) := c + s * ((A.encard : ℝ≥0∞) + B.encard)
  let T (A B : Set Site) := w A B * D L β 1 B A * D L β 1 A B
  let Q (A B : Set Site) := w A B * ((A.encard : ℝ≥0∞) / (B.encard : ℝ≥0∞)) * D L β 1 A B ^ 2
  have hh := Auxiliary276.core hb w (D L β 1) (D L β 1)
    (by intros; simp only [w, (add_left_injective _).encard_image])
    (fun A B h => Auxiliary276.finLift2_zero f A B h)
    (fun z A B => Auxiliary276.finLift2_image f (fun a b u => Auxiliary276.loss_image_finset L β 1 g a b u) z A B)
  have hw : (fun A B => w B A) = w := by funext A B; simp [w,add_comm]
  have hv : (fun A B : Set Site => w B A * ((A.encard : ℝ≥0∞) / (B.encard : ℝ≥0∞)) * D L β 1 A B ^ 2) = Q :=
    funext fun A => funext fun B => by rw [show w B A = w A B from congrFun (congrFun hw A) B]
  rw [hv] at hh
  have hq : 2 * Auxiliary276.Ebr L β T ≤ 2 * Auxiliary276.Ebr L β Q := by rw [two_mul (Auxiliary276.Ebr L β Q)]; exact hh
  have he (A B : Shape) (ha : A.Nonempty) := e_eq hL hb A B ha 1 1 one_pos
    (by rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, Auxiliary274.vm_eq hb _ (.inl rfl)]; simp [gx])
  rw [scale_pair hb _ T (ENNReal.ofReal (gx L β) ^ 2) (by finiteness),
    scale_pair hb _ Q (ENNReal.ofReal (gx L β) ^ 2) (by finiteness)]
  · exact mul_le_mul_right ((ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).1 hq) _
  all_goals
    intro A B hA hB
    have hn := Finset.card_pos.mpr hB
    simp only [he A B hA, he B A hB,Q,T,w,mark,ENNReal.ofReal_one,
      Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,show ((1 : ℕ+) : ℕ) = 1 from rfl]
  all_goals try ring1
  let q := (A.card : ℝ≥0∞) / (B.card : ℝ≥0∞)
  have hd : q * (B.card : ℝ≥0∞) = A.card := ENNReal.div_mul_cancel (by positivity) (by finiteness)
  conv_rhs => rw [show ∀ x y z : ℝ≥0∞, x * (A.card * B.card * (z * q * y ^ 2)) =
    x * (A.card * (q * B.card) * (z * y ^ 2)) from fun x y z => by ring, hd]
  ring
theorem weighted_opposite (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (c s : ℝ≥0∞) (hc : c ≠ ⊤) (hs : s ≠ ⊤) :
    pairSum L β (fun A B => mark c s A B * (e L β 1 B A * e L β 1 A B)) ≤
      avg L β (fun F x y => (c + s * F.card) * costD L β F 1 1 x y + s * costD L β F 1 2 x y) := by
  refine (opposite hL hb c s).trans ?_
  rw [← pairs_eq hb]
  apply lintegral_mono
  intro ω
  dsimp only
  apply ENNReal.div_le_div_right
  unfold finLift
  split
  · simp only [ct_add,ct_mul,Finset.sum_add_distrib, ← Finset.mul_sum]
    exact weighted hL hb _ c s hc hs
  · exact le_rfl
theorem gapH_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    avg L β (gapH L β) ≤ 4 * path L β (n := 1) (hcost L β 0) := by
  have he : avg L β (gapH L β) = pairs L β (pairH L β) :=
    congrArg (fun u => rootBracket L β (fun _ => finLift u)) (funext fun F => (pair_form hL hb F).1)
  have ha := weighted_opposite hL hb 4 0 (by simp) (by simp)
  simp only [mark, zero_mul,add_zero,← mul_assoc] at ha
  rw [he,pairs_eq hb,path_one]
  refine ha.trans ?_
  have hd (F : Shape) (x y : Site) : costD L β F 1 1 x y ≤ hcost L β 0 (n := 1) (fun _ => F) x y := by
    have hu : pathUnion (fun _ : Fin 1 => F) = F := by simp [pathUnion, Finset.univ_unique]
    simp only [hcost,hu,d_zero hL hb, ← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
    exact le_add_self
  rw [avg,avg,rootBracket,rootBracket,← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono
  intro ω
  simp only [finLift,ct_mul, ← Finset.mul_sum,div_eq_mul_inv, ← mul_assoc]
  split
  · apply mul_le_mul_left
    apply mul_le_mul_right
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => tsum_le_tsum fun _ =>
      tsum_le_tsum fun _ => mul_le_mul_right (hd ..) _
  · simp
abbrev mixed (L : ℕ) (β : ℝ≥0) (F B : Shape) := 2 * e L β 1 B F * e L β 2 F B + 2 * e L β 2 B F * e L β 1 F B
theorem pair_add (hb : (β : ℝ≥0∞) < criticalIntensity L) (f g : Shape → Shape → ℝ≥0∞) :
    pairSum L β (fun A B => f A B + g A B) = pairSum L β f + pairSum L β g := by
  let t (f : Shape → Shape → ℝ≥0∞) (A B : Set Site) := mergeRate L A B * finLift (fun a => finLift (f a) B) A
  have he : t (fun A B => f A B + g A B) = fun A B => t f A B + t g A B := by
    funext A B
    by_cases h : A.Finite <;> by_cases k : B.Finite <;> simp [t,finLift,h,k,mul_add]
  change (rootBracket L β fun ω A =>
    ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, t (fun A B => f A B + g A B) A C) = _
  rw [he]
  exact Auxiliary45.rootBracket_pair_add hb (t f) (t g)
theorem gapM_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    avg L β (gapM L β) ≤ 4 * (path L β (acost L β (0 : Fin 1)) +
      path L β (n := 1) (kcost L β)) + pairSum L β (mixed L β) := by
  have he : avg L β (gapM L β) = pairs L β (pairM L β) :=
    congrArg (fun u => rootBracket L β (fun _ => finLift u)) (funext fun F => (pair_form hL hb F).2)
  have hp : pairM L β = fun F B => mark 0 4 F B * (e L β 1 B F * e L β 1 F B) + mixed L β F B :=
    funext fun A => funext fun B => by simp only [pairM,pairH,mark,mixed]; ring
  rw [he,pairs_eq hb,hp,pair_add hb,path_one,path_one,← avg_add]
  refine add_le_add_left ((weighted_opposite hL hb 0 4 (by simp) (by simp)).trans ?_) _
  have h₀ (g : Shape → Test) : 4 * avg L β g = avg L β (fun F x y => 4 * g F x y) := by
    rw [avg,avg,rootBracket,rootBracket,← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_congr fun ω => by
      simp only [finLift,ct_mul, ← Finset.mul_sum,div_eq_mul_inv, ← mul_assoc]
      split <;> simp
  rw [h₀]
  refine avg_mono fun F x y => ?_
  have hu : pathUnion (fun _ : Fin 1 => F) = F := by simp [pathUnion, Finset.univ_unique]
  rw [zero_add,mul_assoc,← mul_add]
  apply mul_le_mul_right
  simp only [acost,kcost,hu,cost,costD]
  exact add_le_add (le_add_right (le_add_right (mul_le_mul_right
    le_add_self _))) le_add_self
abbrev cross (L : ℕ) (β : ℝ≥0) (A B : Set Site) := 2 * D L β 1 B A * D L β 2 A B + 2 * D L β 2 B A * D L β 1 A B
abbrev opposite11 (L : ℕ) (β : ℝ≥0) (A B : Set Site) := D L β 1 B A * D L β 1 A B
theorem first_pair (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {b : ℝ} (hm : major L β (0 : Fin 1) 0 b) :
    Auxiliary276.Ebr L β (opposite11 L β) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2 * flowLambda L β) ≤
      ENNReal.ofReal b := by
  have hg := gpos hL hb
  have hgap := gapH_le hL hb
  have hep : avg L β (gapH L β) = pairs L β (pairH L β) :=
    congrArg (fun u => rootBracket L β (fun _ => finLift u)) (funext fun F => (pair_form hL hb F).1)
  have h₁ (A B : Shape) (ha : A.Nonempty) := e_eq hL hb A B ha 1 1 one_pos
    (by rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, Auxiliary274.vm_eq hb _ (.inl rfl)]; simp [gx])
  rw [hep,pairs_eq hb,scale_pair hb _ (opposite11 L β) (4 * ENNReal.ofReal (gx L β ^ 2))
    (by finiteness),mul_assoc] at hgap
  · have hh := (ENNReal.mul_le_mul_iff_right (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)).mp hgap
    have he : gx L β * cycleUnitU L β 2 = gx L β ^ 2 * (flowG L β * chiReal L β ^ 2 * flowLambda L β) :=
      by unfold cycleUnitU gx; ring
    refine le_trans ?_ (le_add_right (le_add_right le_rfl) |>.trans hm)
    change _ ≤ path L β (n := 1) (hcost L β 0) / ENNReal.ofReal (gx L β * cycleUnitU L β 2)
    rw [he, ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.mul_div_mul_left _ _
      (by positivity : ENNReal.ofReal (gx L β ^ 2) ≠ 0) (by finiteness)]
    exact ENNReal.div_le_div_right hh _
  · intro A B ha hb'
    rw [pairH,h₁ A B ha,h₁ B A hb',ENNReal.ofReal_pow hg.le,ENNReal.ofReal_one,opposite11]
    change 4 * (D L β 1 B A * _ ) * (D L β 1 A B * _) = _
    ring
theorem cap_pair (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) {b : ℝ} (hm : major L β (0 : Fin 1) 0 b) {t : ℝ} (ht : 0 < t) (Q : ℕ) :
    Auxiliary276.Ebr L β (opposite12 L β) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2 * flowLambda L β) ≤
      ENNReal.ofReal (2 * t) * ENNReal.ofReal b +
        ENNReal.ofReal (momentRatio L β Q * (t⁻¹)^Q / flowG L β ^ 2 / flowLambda L β) := by
  let r := momentRatio L β Q * (t⁻¹)^Q / flowG L β ^ 2
  have h : Auxiliary415.pairNum L β (opposite12 L β) ≤ Auxiliary415.pairNum L β (fun A B =>
      ENNReal.ofReal (2 * t) * opposite11 L β A B + ENNReal.ofReal r * 1) := by
    apply Auxiliary415.pairNum_mono_on
    rintro ω B ⟨x,hx⟩ _
    rw [mul_one]
    by_cases ha : (cluster ω 0).Finite
    · by_cases hc : B.Finite
      · obtain ⟨A,hA⟩ := ha.exists_finset_coe
        obtain ⟨C,rfl⟩ := hc.exists_finset_coe
        rw [← hA]
        exact cap_pt hL hb A C ⟨0,show 0 ∈ (A : Set Site) by rw [hA]; exact mem_cluster_self ..⟩
          ⟨x,show x ∈ (C : Set Site) by rw [← hx]; exact mem_cluster_self ..⟩ ht Q
      · simp [opposite12,D,finLift,hc]
    · simp [opposite12,D,finLift,ha]
  rw [Auxiliary415.pairNum_add hb,Auxiliary415.pairNum_const_mul ENNReal.ofReal_ne_top,
    Auxiliary415.pairNum_const_mul ENNReal.ofReal_ne_top] at h
  refine (ENNReal.div_le_div_right h _).trans ?_
  rw [ENNReal.add_div,mul_div_assoc,mul_div_assoc]
  refine add_le_add (mul_le_mul_right (first_pair hL hb hm) _) ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (Auxiliary243.flowG_pos hL hb).le (sq_nonneg _)),ENNReal.ofReal_div_of_pos hl,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_assoc]
  exact ENNReal.div_le_div_right ((mul_le_mul_right (Auxiliary2963.pair_one_le hL hb) _).trans_eq (mul_one _)) _
theorem cross_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Auxiliary276.Ebr L β (cross L β) = 4 * Auxiliary276.Ebr L β (opposite12 L β) := by
  let f (m : ℕ) (A B : Shape) := lossFin L β A m B /
    ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card)
  let g := opposite12 L β
  have hs (m : ℕ) (z : Site) (A B : Set Site) :
      D L β m ((· + z) '' A) ((· + z) '' B) = D L β m A B :=
    Auxiliary276.finLift2_image (f m) (fun a b w => Auxiliary276.loss_image_finset L β m _ a b w) z A B
  have he : Auxiliary276.Ebr L β g = Auxiliary276.Ebr L β (fun A B => g B A) := by
    rw [Auxiliary276.Ebr_eq hb, Auxiliary276.Ebr_eq hb]
    exact Auxiliary276.lintegral_Rrow_swap L β g (by intros; simp only [g,opposite12,hs])
      (fun A B h => by unfold g opposite12; rw [show D L β 2 A B = 0 from Auxiliary276.finLift2_zero (f 2) A B h, mul_zero])
  have hm : cross L β = fun A B => 2 * (g A B + g B A) := by
    funext A B; unfold cross g opposite12; ring
  change Auxiliary415.pairNum L β (cross L β) = 4 * Auxiliary415.pairNum L β g
  change Auxiliary415.pairNum L β g = Auxiliary415.pairNum L β (fun A B => g B A) at he
  rw [hm,Auxiliary415.pairNum_const_mul (by simp),Auxiliary415.pairNum_add hb,← he]; ring
theorem mixed_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    pairSum L β (mixed L β) / ENNReal.ofReal (gx L β * cycleUnitU L β 2 * zetaReal L β) =
      Auxiliary276.Ebr L β (cross L β) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2 * flowLambda L β) := by
  have hg := gpos hL hb
  have hz := zpos hb
  have hu : gx L β * cycleUnitU L β 2 * zetaReal L β = gx L β ^ 2 * zetaReal L β *
      (flowG L β * chiReal L β ^ 2 * flowLambda L β) := by unfold gx cycleUnitU; ring
  have h₁ (A B : Shape) (ha : A.Nonempty) := e_eq hL hb A B ha 1 1 one_pos
    (by rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, Auxiliary274.vm_eq hb _ (.inl rfl)]; simp [gx])
  have h₂ (A B : Shape) (ha : A.Nonempty) := e_eq hL hb A B ha 2 _ hz
    (by rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, Auxiliary274.vm_eq hb _ (.inr rfl)]; simp [gx,mul_assoc])
  simp only [show ((1 : ℕ+) : ℕ) = 1 from rfl, show ((2 : ℕ+) : ℕ) = 2 from rfl] at h₁ h₂
  rw [hu, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hz.le),
    scale_pair hb _ (cross L β) (ENNReal.ofReal (gx L β ^ 2 * zetaReal L β)) (by finiteness),
    ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)]
  intro A B ha hb'
  rw [mixed,h₁ A B ha,h₁ B A hb',h₂ A B ha,h₂ B A hb', ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow hg.le,ENNReal.ofReal_one,cross]
  ring
theorem clock_projection (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) {b : ℝ} (hm : major L β (0 : Fin 1) 0 b) :
    ENNReal.ofReal (clockRhoH L β / (gx L β * cycleUnitU L β 2) +
      clockRhoM L β / (gx L β * cycleUnitU L β 2 * zetaReal L β)) ≤
      5 * ENNReal.ofReal b + 4 * Auxiliary276.Ebr L β (opposite12 L β) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2 * flowLambda L β) := by
  rw [← cross_eq hb]
  refine (clock_split hL hb hl hm).trans ?_
  refine (add_le_add_right (add_le_add (ENNReal.div_le_div_right (gapH_le hL hb) _)
    (ENNReal.div_le_div_right (gapM_le hL hb) _)) _).trans ?_
  rw [ENNReal.add_div, mixed_eq hL hb, mul_div_assoc, mul_div_assoc, ENNReal.add_div,
    ← add_assoc (4 * _) (4 * _), ← mul_add, ← add_assoc, ← add_assoc (_ / _) (_ / _) (_ / _)]
  refine le_trans (add_le_add_left (add_le_add_right (mul_le_mul_right hm 4) _) _) ?_
  exact le_of_eq (by ring)
/-- The full path estimates, with a scalar clock error involving just one normalized volume moment. -/
theorem uniform_projection (rankMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ)
    (h : ∀ (n : ℕ) (_ : NeZero n),
    ∃ c > (0 : ℝ), ∀ M : ℝ, ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 → ∀ i : Fin n, major L β i k (C * flowLambda L β ^ c)) :
    ∃ c > (0 : ℝ), ∃ Q : ℕ, ∀ M : ℝ, ∃ g > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        0 < gx L β ∧ 0 < zetaReal L β ∧
        clockRhoH L β / (gx L β * cycleUnitU L β 2) +
          clockRhoM L β / (gx L β * cycleUnitU L β 2 * zetaReal L β) ≤
          (13 * C + 4 * (momentRatio L β Q / g ^ 2)) * flowLambda L β ^ c ∧
        ∀ b ≥ C * flowLambda L β ^ c, ∀ (n : ℕ) [NeZero n], n ≤ rankMax → atRank L β n b := by
  classical
  choose d hd hd' using fun j : Fin (rankMax+1) => h (j.val + 1) inferInstance
  obtain ⟨c, hc, hcd⟩ := min_pos d hd
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((c/2 + 2) / (c/2))
  have hQ' := (div_le_iff₀' (by positivity : 0 < c/2)).mp hQ
  refine ⟨c/2,by positivity,Q,fun M => ?_⟩
  obtain ⟨g,hg,Ng,hG⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀₁
  choose t ht ht' using fun j => hd' j M
  obtain ⟨τ, hτ, hτt⟩ := min_pos t ht
  refine ⟨g,hg,τ,hτ,?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  choose D hD N hN using fun j => ht' j τe hτe (hτe'.trans (hτt j))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C,hC,hDC⟩ := max_pos D hD
  refine ⟨C,hC,max (max (max 1 ⌈c₀⁻¹⌉₊) Ng) (Finset.univ.sup N),?_⟩
  intro L hL T hE β hb hs hT
  obtain ⟨hL',hN'⟩ := max_le_iff.mp hL
  obtain ⟨⟨hL1,hLc⟩,hLg⟩ := (and_congr_left' max_le_iff).mp (max_le_iff.mp hL')
  have hl := Auxiliary242.lambda_le_one hL1 hLc hE.1 hb hs hT
  have hp := mul_pos hC (Real.rpow_pos_of_pos hl.1 c)
  have key (j : Fin (rankMax + 1)) (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1)
      (i : Fin (j.val + 1)) : major L β i k (C * flowLambda L β ^ c) := by
    have u := hN j L ((Finset.le_sup (f := N) (Finset.mem_univ j)).trans hN') T hE β hb hs hT k hk i
    apply major_mono (a := D j * flowLambda L β ^ d j) _ (mul_le_mul (hDC j)
      (Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2 (hcd j)) (Real.rpow_nonneg hl.1.le _) hC.le)
    exact u
  refine ⟨gpos hL1 hb, zpos hb, ?_, ?_⟩
  · have hm := key 0 0 (by simp) 0
    obtain ⟨β₀,hb₀,h₀⟩ := Auxiliary415.exists_start hL1 (by unfold entryS0; positivity : 0 ≤ entryS0 L)
    have hg' := (hG L hLg T hE.1 β₀ hb₀ h₀ β hb hs hT).2.2
    have hz : 0 ≤ momentRatio L β Q := by
      unfold momentRatio; have := zpos hb
      have := chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
      positivity
    have ht := Real.rpow_pos_of_pos hl.1 (-(c/2))
    have hx := clock_projection hL1 hb hl.1 hm
    rw [mul_div_assoc] at hx
    have hu := hx.trans (add_le_add_right (mul_le_mul_right (cap_pair hL1 hb hl.1 hm ht Q) 4) _)
    have hd0 := hl.1; have hgp := Auxiliary243.flowG_pos hL1 hb
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    refine le_trans hu (le_trans ?_ (ENNReal.ofReal_le_ofReal (cap_arith hl.1 hl.2 hc hC hg hg' hz hQ')))
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.le)]
    simp only [ENNReal.ofReal_ofNat, le_refl]
  · intro b hb' n hn hn'
    have hu : C * flowLambda L β ^ c ≤ b := le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2 (by linarith : c / 2 ≤ c)) hC.le) hb'
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      exact rank_bound hL1 hb hl.1 (hp.le.trans hu)
        (fun k hk i => major_mono (key ⟨n, by omega⟩ k hk i) hu)
end
end Auxiliary1100
end Z6
