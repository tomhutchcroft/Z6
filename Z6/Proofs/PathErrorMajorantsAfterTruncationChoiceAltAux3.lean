module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
public import Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.VolumeMarkedPathFiniteness
import all Z6.Proofs.ExteriorDeficitByRootExposure
import all Z6.Proofs.CappedDeficitPathDomainChangeBoundsAux
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.ExteriorDeficitDomainOrderOnLattice
import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplit
import all Z6.Proofs.ClockGeneratorRawVolumeEquationAux
import Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux2
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux

/-!
# Exterior root integrals at fixed contact labels

Integrability is needed to pass from the positive root averages to the real contact tests.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977.PathErrorMajorantsAfterTruncationChoice

noncomputable section

open Auxiliary1100
variable {L : ℕ} {β : ℝ≥0}

def waveRoots (L : ℕ) (β : ℝ≥0) (k : Space) (U : Shape) (u v : Site) :=
  root L β U u (fun B => ENNReal.ofReal (H L β k U B v)) +
    root L β U v (fun B => ENNReal.ofReal (H L β (-k) U B u))

def momentRoots (L : ℕ) (β : ℝ≥0) (U : Shape) (u v : Site) :=
  root L β U u (rr L β 2 U v) + root L β U v (ss L β U u)

def waveTest (L : ℕ) (β : ℝ≥0) (k : Space) (F : Shape) (b c : Site) :=
  ct L F b c (waveRoots L β k F)

def momentTest (L : ℕ) (β : ℝ≥0) (F : Shape) (b c : Site) :=
  ct L F b c (momentRoots L β F)

private def Regular (f : Shape → Site → ℝ) : Prop :=
  (∀ B x, 0 ≤ f B x) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ B x, |f B x| ≤ C * (B.card : ℝ)^2

private theorem avg_eq (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape) (x y : Site) {f : Shape → Site → ℝ} (hf : Regular f) :
    Integrable (fun ω => finLift (fun B => f B y) (clusterOff F ω x)) (percolationMeasure L β) := by
  obtain ⟨-,C,hC,h⟩ := hf
  refine ⟨(measurable_finLift_off F x _).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun ω =>
    Auxiliary889.lift_bound hC (fun B => h B y) (clusterOff F ω x)) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Auxiliary47.offMoment_lt_top hb F 2 x)

private theorem root_exact (hb : (β : ℝ≥0∞) < criticalIntensity L) (hp : 0 < gx L β)
    (F : Shape) (b c : Site) {f g : Shape → Site → ℝ} (hf : Regular f) (hg : Regular g) :
    ct L F b c (fun u v =>
      root L β F u (fun B => ENNReal.ofReal (gx L β * f B v)) +
      root L β F v (fun B => ENNReal.ofReal (gx L β * g B u))) =
      ENNReal.ofReal (gx L β * F18.rootErrors L β F b c f g) := by
  have hn (x y : Site) (ω : Ω) : 0 ≤ finLift (fun B => f B y) (clusterOff F ω x) +
      finLift (fun B => g B x) (clusterOff F ω y) := by
    unfold finLift
    split_ifs <;> exact add_nonneg (by first | exact hf.1 .. | exact le_rfl)
      (by first | exact hg.1 .. | exact le_rfl)
  rw [ENNReal.ofReal_mul hp.le, F18.rootErrors, Auxiliary1299.contact_eq _ _ _ _ _
    (fun x y => integral_nonneg (hn x y))]
  change _ = ENNReal.ofReal (gx L β) * ct L F b c (fun u v => ENNReal.ofReal
    (∫ ω, finLift (fun B => f B v) (clusterOff F ω u) +
      finLift (fun B => g B u) (clusterOff F ω v) ∂percolationMeasure L β))
  rw [← ct_mul]
  refine congrArg (ct L F b c) (funext fun u => funext fun v => ?_)
  erw [ofReal_integral_eq_lintegral_ofReal
    ((avg_eq hb F u v hf).add (avg_eq hb F v u hg)) (Eventually.of_forall (hn _ _)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, root, root,
    ← lintegral_add_left (measurable_finLift_off F u _)]
  apply lintegral_congr
  intro ω
  simp only [Pi.add_apply, finLift]
  split_ifs <;> simp [*, ENNReal.ofReal_add (hf.1 ..) (hg.1 ..), ENNReal.ofReal_mul hp.le, mul_add]

private def waveSide (L : ℕ) (β : ℝ≥0) (k : Space) (F B : Shape) (v : Site) :=
  ‖Auxiliary580.resid L β k B F * phasedDeletionIncrement L β F B v k‖

private theorem wave_reg (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1) (F : Shape) :
    Regular (waveSide L β k F) := by
  have hg := (flowG_flowV_bounds hL hb).1
  refine ⟨fun _ _ => norm_nonneg _, 4 / flowG L β * (volumeMoment L β 1).toReal,
    by positivity, fun B x => ?_⟩
  obtain rfl | hn := B.eq_empty_or_nonempty
  · simp [waveSide, Auxiliary580.resid]
  change |‖(B.card : ℂ) * Auxiliary541.diffMark L β F B k * phasedDeletionIncrement L β F B x k‖| ≤ _
  rw [abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_natCast]
  have hB : (B.card : ℝ) ≤ (B.card : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) B.card
  have hd := (Auxiliary541.phase_le hb F B x k).trans ((le_abs_self _).trans (Auxiliary889.delta_bound hb 1 F B x))
  rw [PNat.val_ofNat] at hd
  refine (mul_le_mul (mul_le_mul hB (Auxiliary541.dm_le hL hb hg k hk F B hn) (norm_nonneg _)
    (by positivity)) hd (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem wave_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1) (F : Shape) (b c : Site) :
    waveTest L β k F b c = ENNReal.ofReal (Auxiliary541.errH L β k F b c) := by
  unfold waveTest waveRoots
  simp only [phase_eq hL hb]
  exact root_exact hb (gpos hL hb) F b c (wave_reg hL hb k hk F)
    (wave_reg hL hb (-k) (by rwa [norm_neg]) F)

private def mLeft (L : ℕ) (β : ℝ≥0) (F B : Shape) (v : Site) :=
  |(B.card : ℝ) * contactResidual L β 1 B F * momentDeletionIncrement L β F B 2 v|
private def mRight (L : ℕ) (β : ℝ≥0) (F B : Shape) (v : Site) :=
  |2 * (B.card : ℝ)^2 * contactResidual L β 1 B F * momentDeletionIncrement L β F B 1 v| +
  |zetaReal L β * B.card * contactResidual L β 2 B F * momentDeletionIncrement L β F B 1 v|

private theorem m_reg (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape) :
    Regular (mLeft L β F) ∧ Regular (mRight L β F) := by
  obtain ⟨C,hC,hc⟩ := Auxiliary889.residual_bound hL hb 1
  obtain ⟨D,hD,hd⟩ := Auxiliary889.residual_bound hL hb 2
  constructor
  · refine ⟨fun _ _ => abs_nonneg _, C * (volumeMoment L β 2).toReal, by positivity, fun B x => ?_⟩
    rw [mLeft, abs_abs]
    exact Auxiliary889.simple_root hb 2 hC hc F x B
  · have hz := zpos hb
    refine ⟨fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _),
      (2*C + zetaReal L β*D) * (volumeMoment L β 1).toReal, by positivity, fun B x => ?_⟩
    have hB : (B.card : ℝ) ≤ (B.card : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) B.card
    have h1 : |contactResidual L β 1 B F| ≤ C := hc B F
    have h2 : |contactResidual L β 2 B F| ≤ D := hd B F
    have hx := Auxiliary889.delta_bound hb 1 F B x
    rw [PNat.val_ofNat] at hx
    unfold mRight
    rw [abs_of_nonneg (by positivity)]
    simp only [abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg hz.le, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2 * (B.card : ℝ)^2 * C * (volumeMoment L β 1).toReal +
          zetaReal L β * (B.card : ℝ)^2 * D * (volumeMoment L β 1).toReal := by gcongr
      _ = _ := by ring

theorem moment_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape) (b c : Site) :
    momentTest L β F b c = ENNReal.ofReal (Auxiliary541.errK L β F b c) := by
  obtain ⟨hf,hg⟩ := m_reg hL hb F
  refine Eq.trans ?_ (root_exact hb (gpos hL hb) F b c hf hg)
  have h1 (v B) : rr L β 2 F v B = ENNReal.ofReal (gx L β * mLeft L β F B v) := by
    rw [rr, mLeft, first_eq hL hb, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (ink_pos hb ..)]
    congr 1
    ring
  have h2 (v B) : ss L β F v B = ENNReal.ofReal (gx L β * mRight L β F B v) := by
    simp only [ss, mRight, first_eq hL hb, second_eq hL hb, abs_mul, abs_pow, Nat.abs_cast,
      abs_of_nonneg (ink_pos hb ..), abs_of_nonneg (zpos hb).le, abs_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  unfold momentTest momentRoots
  exact congrArg (ct L F b c) (funext fun u => funext fun v =>
    congrArg₂ (· + ·) (congrArg (root L β F u) (funext (h1 v)))
      (congrArg (root L β F v) (funext (h2 u))))

def Invariant (f : Shape → Site → Site → ℝ≥0∞) :=
  ∀ F b c z, f (F.image (· + z)) (b+z) (c+z) = f F b c

theorem ct_invariant (g : Shape → Test) (h : Invariant g) :
    Invariant (fun F b c => ct L F b c (g F)) := by
  intro F b c z
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ F)
    (q := fun x => x ∉ F.image (· + z)) (by intro x; simp)
  dsimp only [ct, Out]
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun y => ?_
  change ENNReal.ofReal (interaction L ((x.val+z)-(b+z)) * interaction L ((y.val+z)-(c+z))) *
    g (F.image (· + z)) (x.val+z) (y.val+z) = _
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, h]

private theorem root_shift (L : ℕ) (β : ℝ≥0) (F : Shape) (x z : Site) (f g : Shape → ℝ≥0∞)
    (h : ∀ B, f (B.image (· + z)) = g B) :
    root L β (F.image (· + z)) (x+z) f = root L β F x g := by
  unfold root
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  rw [Auxiliary227.clusterOff_shiftConfig]
  generalize clusterOff F ω x = A
  by_cases ha : A.Finite
  · obtain ⟨B,rfl⟩ := ha.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe, h]
  · have hn : ¬ ((· + z) '' A).Finite := mt (Set.finite_image_iff (add_left_injective z).injOn).mp ha
    simp only [finLift, ha, hn, ↓reduceDIte]

private theorem tpo_shift (L : ℕ) (β : ℝ≥0) (F : Shape) (x y z : Site) :
    twoPointOff L β (F.image (· + z)) (x+z) (y+z) = twoPointOff L β F x y := by
  unfold twoPointOff
  rw [← (measurePreserving_shiftConfig L β z).measure_preimage_emb (shiftConfig z).measurableEmbedding]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, Auxiliary227.clusterOff_shiftConfig,
    (add_left_injective z).mem_set_image]

private theorem phase_add (k : Space) (x z : Site) :
    F16.latticePhase k (x+z) = F16.latticePhase k z * F16.latticePhase k x := by
  simpa only [sub_neg_eq_add, ← Auxiliary580.phase_neg, neg_neg] using Auxiliary580.phase_sub k x (-z)

private theorem del_shift (L : ℕ) (β : ℝ≥0) (k : Space) (F B : Shape) (x z : Site) :
    phasedDeletionIncrement L β (F.image (· + z)) (B.image (· + z)) (x+z) k =
    F16.latticePhase k z * phasedDeletionIncrement L β F B x k := by
  unfold phasedDeletionIncrement
  rw [← (Equiv.addRight z).tsum_eq, ← tsum_mul_left, ← Finset.image_union]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, tpo_shift, phase_add, mul_assoc]

private theorem H_shift (L : ℕ) (β : ℝ≥0) (k : Space) (F B : Shape) (v z : Site) :
    H L β k (F.image (· + z)) (B.image (· + z)) (v+z) = H L β k F B v := by
  have h (k : Space) : ‖F16.latticePhase k z‖ = 1 := by simp [F16.latticePhase]
  have hs : fourierVolume (-k) (B.image (· + z)) =
      F16.latticePhase (-k) z * fourierVolume (-k) B := by
    unfold fourierVolume
    rw [Finset.sum_image (add_left_injective z).injOn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => phase_add _ _ _
  have ha : (∑' x, (attachWeight L (B.image (· + z)) x : ℂ) * ∑' y, F16.latticePhase (-k) y *
      ((twoPointOff L β ((F ∪ B).image (· + z)) x y).toReal : ℂ)) =
      F16.latticePhase (-k) z * ∑' x, (attachWeight L B x : ℂ) *
        ∑' y, F16.latticePhase (-k) y * ((twoPointOff L β (F ∪ B) x y).toReal : ℂ) := by
    rw [← (Equiv.addRight z).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [Equiv.coe_addRight, Auxiliary227.attachWeight_image]
    rw [mul_left_comm (F16.latticePhase _ _), ← (Equiv.addRight z).tsum_eq]
    apply congrArg ((attachWeight L B x : ℂ) * ·)
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by simp only [Equiv.coe_addRight, phase_add, tpo_shift, mul_assoc]
  unfold H
  rw [del_shift, norm_mul (F16.latticePhase _ _), h, one_mul, hs, ← Finset.image_union, ha,
    mul_left_comm _ (F16.latticePhase (-k) z) (fourierVolume (-k) B), ← mul_sub, norm_mul, h, one_mul]

theorem wave_invariant (L : ℕ) (β : ℝ≥0) (k : Space) : Invariant (waveTest L β k) := by
  apply ct_invariant
  intro F u v z
  exact congrArg₂ (· + ·)
    (root_shift L β F u z _ _ (fun B => congrArg ENNReal.ofReal (H_shift L β k F B v z)))
    (root_shift L β F v z _ _ (fun B => congrArg ENNReal.ofReal (H_shift L β (-k) F B u z)))

theorem moment_invariant (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Invariant (momentTest L β) := by
  apply ct_invariant
  intro F u v z
  unfold momentRoots
  refine congrArg₂ (· + ·) (root_shift L β F u z _ _ ?_) (root_shift L β F v z _ _ ?_)
  all_goals
    intro B
    simp only [rr, ss, first_eq hL hb, second_eq hL hb, contactResidual,
      Auxiliary1205.attachRate_translate, Auxiliary227.contactLoss_image, momentDeletionIncrement,
      ← Finset.image_union, Auxiliary227.offMoment_image, Finset.card_image_of_injective _ (add_left_injective z)]

/-! The order of vertex deficits controls the phase before summing the labels. -/

theorem phase_alt (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape)
    (x y : Site) (k : Space) : ‖d L β k F x y‖ ≤ offDeficit L β F 1 1 x y := by
  have h := Auxiliary580.vsum hb F x y k
  rw [d, ← h.tsum_prod, (Auxiliary47.offDeficit_one_eq_tsum_vertex hb F x y).2]
  apply (norm_tsum_le_tsum_norm h.norm).trans_eq
  exact tsum_congr fun p => by
    rw [norm_mul, F16.latticePhase, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg ..)]

theorem phase_change (hb : (β : ℝ≥0∞) < criticalIntensity L) (F B : Shape)
    (x y : Site) (k : Space) :
    ‖d L β k F x y - d L β k (F ∪ B) x y‖ ≤
      |offDeficit L β F 1 1 x y - offDeficit L β (F ∪ B) 1 1 x y| := by
  have h := Auxiliary580.vsum hb F x y k
  have h' := Auxiliary580.vsum hb (F ∪ B) x y k
  have he := Auxiliary47.offDeficit_one_eq_tsum_vertex hb F x y
  have he' := Auxiliary47.offDeficit_one_eq_tsum_vertex hb (F ∪ B) x y
  rw [d, d, ← h.tsum_prod, ← h'.tsum_prod, ← h.tsum_sub h', he.2, he'.2,
    ← he.1.tsum_sub he'.1]
  refine (norm_tsum_le_tsum_norm (h.sub h').norm).trans ((le_of_eq ?_).trans (le_abs_self _))
  refine tsum_congr fun p => ?_
  simp only [← mul_sub, ← Complex.ofReal_sub]
  rw [norm_mul, F16.latticePhase, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
      ((exterior_deficit_domain_order_on_lattice L β hb F (F ∪ B) Finset.subset_union_left).2
        x p.1 y p.2))]

theorem ct_mono (L : ℕ) (F : Shape) (b c : Site) {f g : Test}
    (h : ∀ x y, f x y ≤ g x y) : ct L F b c f ≤ ct L F b c g :=
  tsum_le_tsum fun _ => tsum_le_tsum fun _ => mul_le_mul_right (h ..) _

theorem domain_point (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F B : Shape) (b c : Site) (m : ℕ+) :
    ct L F b c (diff L β F B m) =
      ENNReal.ofReal (clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B) 1 m b c) ∧
    0 ≤ clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B) 1 m b c := by
  let f := offDeficit L β F 1 m
  let g := offDeficit L β (F ∪ B) 1 m
  have hn (x y) : 0 ≤ f x y - g x y := sub_nonneg.mpr
    ((exterior_deficit_domain_order_on_lattice L β hb F (F ∪ B) Finset.subset_union_left).1 1 m x y)
  have he := Auxiliary701.contactSum_add L F b c (fun x y => f x y - g x y) g f
    (by intros; exact (sub_add_cancel ..).symm)
  rw [clock_eq, clockDeficit, show ((1 : ℕ+) : ℕ) = 1 from rfl, he, add_sub_cancel_right]
  refine ⟨?_, Auxiliary701.contactSum_nonneg _ _ _ _ _ fun x y _ _ => hn x y⟩
  rw [Auxiliary1299.contact_eq _ _ _ _ _ hn]
  exact tsum_congr fun x => tsum_congr fun y => by
    unfold diff
    rw [abs_of_nonneg (hn x y)]

def offRate (L : ℕ) (β : ℝ≥0) (F W : Shape) (f : Shape → ℝ≥0∞) :=
  ∫⁻ ω, ∑' B : clustersOff F ω, mergeRate L W B.val * finLift f B.val ∂percolationMeasure L β

private theorem rate_sum (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F W : Shape) (f : Shape → ℝ≥0∞) :
    offRate L β F W f = ∑' B : Shape, Auxiliary93.shapeProb L β F B * mergeRate L W B * f B := by
  unfold offRate
  rw [Auxiliary1301.discrete hb F (fun A => mergeRate L W A * finLift f A)]
  exact tsum_congr fun B => by rw [finLift_coe, mul_assoc]

theorem rate_ct (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F W : Shape) (b c : Site) (g : Shape → Test) :
    ct L F b c (fun x y => offRate L β F W (fun B => g B x y)) =
      offRate L β F W (fun B => ct L F b c (g B)) := by
  simp only [ct, rate_sum hb, ← ENNReal.tsum_mul_left]
  conv_lhs => arg 1; ext x; rw [tsum_comm]
  rw [tsum_comm (ι' := Shape)]
  exact tsum_congr fun B => tsum_congr fun x => tsum_congr fun y => mul_left_comm _ _ _

theorem scalar_domain (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape) (b c : Site) (m : ℕ+) :
    ct L F b c (fun x y => off L β F (fun B => diff L β F B m x y)) =
      Auxiliary1300.D L β m F b c := by
  refine (rate_ct hb F F b c (fun B => diff L β F B m)).trans ?_
  unfold Auxiliary1300.D Auxiliary1300.row offRate
  simp only [(domain_point hb F _ b c m).1, abs_of_nonneg (domain_point hb F _ b c m).2]

theorem marked_domain (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F W : Shape) (b c : Site) :
    ct L F b c (fun x y => offRate L β F W (fun B =>
      ENNReal.ofReal ((B.card : ℝ) * |offDeficit L β F 1 1 x y -
        offDeficit L β (F ∪ B) 1 1 x y|))) =
    offRate L β F W (fun B => ENNReal.ofReal ((B.card : ℝ) *
      (clockDeficit L β F 1 1 b c - clockDeficit L β (F ∪ B) 1 1 b c))) := by
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  erw [rate_ct hb F W b c (fun B x y => (B.card : ℝ≥0∞) * diff L β F B 1 x y)]
  exact congrArg (offRate L β F W) (funext fun B => by rw [ct_mul, (domain_point hb F B b c 1).1])

theorem domain_invariant (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ+) :
    Invariant (Auxiliary1300.D L β m) := by
  intro F b c z
  have he (F : Shape) (b c : Site) :
      Auxiliary1300.D L β m F b c = ∑' B : Shape, Auxiliary93.shapeProb L β F B * mergeRate L F B *
        ENNReal.ofReal |clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B) 1 m b c| :=
    rate_sum hb F F _
  rw [he, he, ← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun B => ?_
  simp only [Auxiliary93.translate_apply, Auxiliary93.shapeProb_shift, ← Finset.image_union,
    Auxiliary1316.clockDeficit_translateV, Finset.coe_image, Auxiliary45.mergeRate_shift]

theorem end_contact (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A D U : Shape) (m : ℕ+) :
    ∑ b ∈ A, ∑ c ∈ D, ct L U b c (fun x y => ENNReal.ofReal (offDeficit L β U 1 m x y)) =
    ENNReal.ofReal (pathEndDeficit L β A D U 1 m) := by
  let q := offDeficit L β U 1 m
  have hq (x y : Site) : 0 ≤ q x y := Auxiliary47.offDeficit_nonneg hb _ 1 m le_rfl m.pos _ _
  have hv (b c : Site) :
      ct L U b c (fun x y => ENNReal.ofReal (q x y)) =
      ∑' x, ∑' y, ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) * q x y) := by
    refine (Auxiliary1299.contact_eq _ _ _ _ _ hq).symm.trans ?_
    change ENNReal.ofReal (clockDeficit L β U 1 m b c) = _
    rw [Auxiliary1299.clock_eq hb]
    simp only [ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg _ _)
      (Bridge.interaction_nonneg _ _)), ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _), q]
  have ha := attachWeight_nonneg L A
  have hd := attachWeight_nonneg L D
  have hs : Summable (fun p : Site × Site => attachWeight L A p.1 * attachWeight L D p.2 *
      ((volumeMoment L β 1).toReal * (volumeMoment L β m).toReal)) :=
    (Summable.mul_of_nonneg (Auxiliary533.summable_aw L A) (Auxiliary533.summable_aw L D) ha hd).mul_right _
  have ht (x y : Site) :
      ENNReal.ofReal (attachWeight L A x * attachWeight L D y * q x y) =
      ∑ b ∈ A, ∑ c ∈ D, ENNReal.ofReal
        (interaction L (x - b) * interaction L (y - c) * q x y) := by
    have hj := Bridge.interaction_nonneg L
    rw [show attachWeight L A x * attachWeight L D y * q x y =
        ∑ b ∈ A, ∑ c ∈ D, interaction L (x - b) * interaction L (y - c) * q x y by
      simp only [attachWeight, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun b _ => ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => mul_nonneg (mul_nonneg (hj _) (hj _)) (hq x y))
    · exact fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hj _) (hj _)) (hq x y)
  change (∑ b ∈ A, ∑ c ∈ D, ct L U b c (fun x y => ENNReal.ofReal (q x y))) =
    ENNReal.ofReal (∑' x, ∑' y, attachWeight L A x * attachWeight L D y * q x y)
  rw [Auxiliary533.ofReal_double_tsum _ (fun x y => mul_nonneg (mul_nonneg (ha x) (hd y)) (hq x y))
    (hs.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (ha p.1) (hd p.2)) (hq p.1 p.2))
      (fun p => mul_le_mul_of_nonneg_left (Auxiliary271.offDeficit_le hb _ 1 m le_rfl m.pos _ _)
        (mul_nonneg (ha p.1) (hd p.2))))]
  simp_rw [hv, ht, Auxiliary533.tsum_finsum_comm]

end
end Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
end Z6
