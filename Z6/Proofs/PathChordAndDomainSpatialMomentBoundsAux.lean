module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import all Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux
import all Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import all Z6.Proofs.PathAndAttachmentSpatialMomentBounds
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import all Z6.Proofs.FixedPathChordTwoContactReductionAux
import all Z6.Proofs.CycleGeneratorChordBoundAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux3
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Assembly.ExteriorDeficitDomainOrderOnLattice
import Z6.Proofs.BetaLeFlowB
import Z6.Assembly.ExplorationScoreVariance
import Z6.Evolution.ScoreDerivative
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux2
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Foundations.TwoPoint.Translation

/-! # Weighted exterior contractions and resolved pair moments -/
public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary582
noncomputable section
open Auxiliary1300 (row row_mul row_add row_mono row_tsum testSum summed summed_eq)
private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Shape := Finset Site
variable {L : ℕ} {β : ℝ≥0}
private theorem flowB_lower {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : (1 / 2 : ℝ) ≤ β) :
    (1 / 2 : ℝ) ≤ flowB L β :=
  hb.trans (beta_le_flowB_of_inputs exploration_score_derivative exploration_score_variance
    box_truncation (@subcritical_uniform_integrability) hL hβ)

private theorem weight_even (ξ : ℝ) (j : ℕ) (z : Site) :
    (1 + ‖latticeEuclid (-z)‖ / ξ) ^ (2 * j) = (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) := by
  have h : latticeEuclid (-z) = -latticeEuclid z := by
    ext i
    exact Int.cast_neg _
  rw [h, norm_neg]

private def hit (L : ℕ) (W : Site → ℝ≥0∞) (b c : Site) (C : Shape) :=
  Auxiliary1300.W L b C * ∑ z ∈ C, W (c - z)

private def hits (L : ℕ) (W : Site → ℝ≥0∞) (b c : Site) (C : Shape) :=
  hit L W b c C + hit L W c b C

private theorem hits_tr (hβ : (β : ℝ≥0∞) < criticalIntensity L) (W : Site → ℝ≥0∞)
    (F : Shape) (b c a : Site) :
    row L β (F.map (Equiv.addLeft a).toEmbedding) (hits L W (a+b) (a+c)) = row L β F (hits L W b c) := by
  have he : F.map (Equiv.addLeft a).toEmbedding = F.image (· + a) := by
    rw [Finset.map_eq_image]; simp [add_comm a]
  unfold row
  rw [he, add_comm a b, add_comm a c, Auxiliary1301.discrete hβ _ (fun A => mergeRate L _ A * finLift _ A),
    Auxiliary1301.discrete hβ F (fun A => mergeRate L _ A * finLift _ A), ← (Auxiliary93.translate a).tsum_eq]
  refine tsum_congr fun C => ?_
  simp only [Auxiliary93.translate_apply, Auxiliary93.shapeProb_shift, finLift_coe]
  simp only [Finset.coe_image,
    Auxiliary45.mergeRate_shift, hits, hit, Auxiliary1300.W, Finset.sum_image (add_left_injective a).injOn,
    add_sub_add_right_eq_sub]

private def loss (L : ℕ) (β : ℝ≥0) (F : Shape) (z y : Site) (C : Shape) (u v : Site) :=
  vertexDeficit L β F u z v y - vertexDeficit L β (F ∪ C) u z v y

private def side (L : ℕ) (β : ℝ≥0) (F : Shape) (z y : Site) (C : Shape) (u v : Site) :=
  (if u ∈ C ∧ z ∈ C then (1 : ℝ) else 0) *
    ((twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal)

-- Test the deletion inequality before contracting its spatial labels.
private def charge (L : ℕ) (W : Site → ℝ≥0∞) (b c : Site)
    (g : Site → Site → Shape → Site → Site → ℝ) (C : Shape) :=
  ∑' z, ∑' y, W (y - z) * testSum L b c (g z y C)

private theorem shift_sum (f : Site → ℝ≥0∞) (x : Site) : ∑' z, f (z - x) = ∑' z, f z :=
  (Equiv.subRight x).tsum_eq f

private theorem leg {W : Site → ℝ≥0∞} (hW : ∀ x y, W (x + y) ≤ W x * W y) {S D : ℝ≥0∞}
    (hS : (∑' z, twoPoint L β z * W z) ≤ S) (hJ : (∑' z, ENNReal.ofReal (interaction L z) * W z) ≤ D)
    (F C : Shape) (b c : Site) :
    charge L W b c (side L β F) C ≤ D * S * hit L W b c C := by
  let J (z : Site) := ENNReal.ofReal (interaction L z)
  let T (z : Site) := twoPoint L β z * W z
  let K (z : Site) := J z * W z
  unfold charge
  rw [tsum_eq_sum (s := C) (fun z hz => by simp [testSum, side, hz]), hit, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hv (y : Site) : W (y-z) * testSum L b c (side L β F z y C) ≤
      Auxiliary1300.W L b C * W (c-z) * ∑' v, K (v-c) * T (y-v) := by
    unfold testSum Auxiliary1300.W
    rw [tsum_eq_sum (s := C) (fun u hu => by simp [side,hu]), Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun v => ?_
    have hw : W (y-z) ≤ W (c-z) * W (v-c) * W (y-v) := by
      rw [show y-z = (c-z) + (v-c) + (y-v) by abel]
      exact (hW _ _).trans (mul_le_mul' (hW _ _) le_rfl)
    have ht : ENNReal.ofReal (side L β F z y C u v) ≤ twoPoint L β (y-v) := by
      simp only [side, hu, hz, and_self, ite_true, one_mul]
      exact (ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
        (Auxiliary227.twoPointOff_le_twoPoint L β F v y)
    exact (mul_le_mul' hw (mul_le_mul' le_rfl ht)).trans_eq (by unfold K T J; ring)
  refine (tsum_le_tsum hv).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, shift_sum T, ENNReal.tsum_mul_right, shift_sum K]
  exact (mul_le_mul' le_rfl (mul_le_mul' hJ hS)).trans_eq (by ac_rfl)

private def DeletionBound (L : ℕ) (β : ℝ≥0) (F : Shape) (b c : Site) :=
  ∀ z y, summed L β F b c (loss L β F z y) ≤ summed L β F b c (side L β F z y) +
    summed L β F b c (fun C u v => side L β F y z C v u)

private theorem budget (hβ : (β : ℝ≥0∞) < criticalIntensity L) {W : Site → ℝ≥0∞}
    (hW : ∀ x y, W (x + y) ≤ W x * W y) (hn : ∀ x, W (-x) = W x) {S D : ℝ≥0∞}
    (hS : (∑' z, twoPoint L β z * W z) ≤ S) (hJ : (∑' z, ENNReal.ofReal (interaction L z) * W z) ≤ D)
    (F : Shape) (b c : Site) (hi : DeletionBound L β F b c) :
    row L β F (charge L W b c (loss L β F)) ≤ D * S * row L β F (hits L W b c) := by
  have e (i j : Site) (g : Site → Site → Shape → Site → Site → ℝ) :
      row L β F (charge L W i j g) = ∑' z, ∑' y, W (y-z) * summed L β F i j (g z y) := by
    unfold charge
    simp only [row_tsum hβ, row_mul hβ, summed_eq hβ]
  have r (z y : Site) : summed L β F b c (fun C u v => side L β F y z C v u) =
      summed L β F c b (side L β F y z) := by
    unfold summed
    rw [tsum_comm]
    exact tsum_congr fun v => tsum_congr fun u => by rw [mul_comm (Auxiliary1300.J L b u : ℝ≥0∞)]
  refine le_trans (b := row L β F (charge L W b c (side L β F)) + row L β F (charge L W c b (side L β F))) ?_ ?_
  · rw [e, e, e, tsum_comm (f := fun z y => W (y-z) * summed L β F c b (side L β F z y)), ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    rw [← tsum_add]
    exact tsum_le_tsum fun y => (mul_le_mul' le_rfl (hi z y)).trans_eq (by rw [mul_add, r, ← neg_sub z y, hn])
  · unfold hits
    rw [row_add hβ, mul_add, ← row_mul hβ, ← row_mul hβ]
    exact add_le_add (row_mono _ fun C => leg hW hS hJ F C b c) (row_mono _ fun C => leg hW hS hJ F C c b)

private def mass (w : Site → ℝ) (q : Site → Site → Site → Site → ℝ) (u v : Site) :=
  ∑' z, ∑' y, ENNReal.ofReal (w (y-z) * q u z v y)

private def total (L : ℕ) (b c : Site) (f : Site → Site → ℝ≥0∞) :=
  ∑' u, ∑' v, ENNReal.ofReal (interaction L (u-b)) * ENNReal.ofReal (interaction L (v-c)) * f u v

private def diff (L : ℕ) (β : ℝ≥0) (F C : Shape) (u z v y : Site) := loss L β F z y C u v

private theorem diff_nn (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F C : Shape) (u z v y : Site) :
    0 ≤ diff L β F C u z v y := sub_nonneg.mpr
  ((exterior_deficit_domain_order_on_lattice L β hβ F (F ∪ C) Finset.subset_union_left).2 u z v y)

private theorem reorder (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z) (F C : Shape) (b c : Site) :
    charge L (fun z => ENNReal.ofReal (w z)) b c (loss L β F) C =
      total L b c (mass w (diff L β F C)) := by
  simp only [charge, testSum, total, mass, diff, ENNReal.ofReal_mul (hw _), ← ENNReal.tsum_mul_left]
  conv_lhs =>
    arg 1; ext z; rw [tsum_comm]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  conv_lhs =>
    arg 1; ext z; rw [tsum_comm]
  rw [tsum_comm]
  exact tsum_congr fun v => tsum_congr fun z => tsum_congr fun y => mul_left_comm _ _ _

private theorem row_norm (F : Shape) (f : Shape → ℂ) (g : Shape → ℝ≥0∞)
    (h : ∀ C, ‖f C‖ₑ ≤ g C) :
    ‖∫ ω, ∑' C : clustersOff F ω, ((mergeRate L F C.val).toReal : ℂ) * finLift f C.val
      ∂percolationMeasure L β‖ₑ ≤ row L β F g := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω =>
    tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun C => ?_)
  rw [eNorm_mul, Auxiliary581.norm_real_cast _ ENNReal.toReal_nonneg]
  refine mul_le_mul' ENNReal.ofReal_toReal_le ?_
  unfold finLift
  split
  · exact h _
  · simp

private def domainKernel (L : ℕ) (β : ℝ≥0) (w : Site → ℝ) (F : Shape) (b c : Site) :=
  ∑' (u : {x : Site // x ∉ F}) (v : {x : Site // x ∉ F}),
    (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) *
      ∫ ω, ∑' C : clustersOff F ω, ((mergeRate L F C.val).toReal : ℂ) *
        finLift (fun B => ∑' z, ∑' y, (w (y - z) : ℂ) * (diff L β F B u z v y : ℂ))
          C.val ∂percolationMeasure L β

private theorem domain_norm (hβ : (β : ℝ≥0∞) < criticalIntensity L) (w : Site → ℝ)
    (hw : ∀ z, 0 ≤ w z) (F : Shape) (b c : Site) :
    ‖domainKernel L β w F b c‖ₑ ≤ row L β F (charge L (fun z => ENNReal.ofReal (w z)) b c (loss L β F)) := by
  simp only [domainKernel, show charge L (fun z => ENNReal.ofReal (w z)) b c (loss L β F) = _
    from funext fun C => reorder (L := L) (β := β) w hw F C b c, total, row_tsum hβ, row_mul hβ]
  refine le_trans ?_ (Auxiliary581.tsum_subtype_le _ {u | u ∉ F})
  refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun u => le_trans ?_
    (Auxiliary581.tsum_subtype_le _ {v | v ∉ F})
  refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun v => ?_
  rw [eNorm_mul, eNorm_mul, Auxiliary581.norm_real_cast _ (Bridge.interaction_nonneg ..),
    Auxiliary581.norm_real_cast _ (Bridge.interaction_nonneg ..)]
  refine mul_le_mul' le_rfl (row_norm _ _ _ fun C =>
    tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun z =>
      tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun y => ?_)
  rw [← Complex.ofReal_mul, Auxiliary581.norm_real_cast _ (mul_nonneg (hw _) (diff_nn hβ ..))]

private def ct (L : ℕ) (β : ℝ≥0) (w : Site → ℝ) (F : Shape) (b c : Site) :=
  ∑' (u : {x : Site // x ∉ F}) (v : {x : Site // x ∉ F}),
    (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) *
      ∑' z, ∑' y, (w (y-z) : ℂ) * (vertexDeficit L β F u z v y : ℂ)

private theorem mass_finite (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z) (W : Site → ℝ≥0∞)
    (he : W = fun z => ENNReal.ofReal (w z)) (hW : ∀ x y, W (x + y) ≤ W x * W y)
    (hn : ∀ x, W (-x) = W x) {s : ℝ} (hs : (∑' z, twoPoint L β z * W z) ≤ ENNReal.ofReal s)
    (F : Shape) (u v : Site) : mass w (vertexDeficit L β F) u v < ⊤ := by
  let T (z : Site) := twoPoint L β z * W z
  have h (z y : Site) : ENNReal.ofReal (w (y-z) * vertexDeficit L β F u z v y) ≤
      W (v-u) * T (z-u) * T (y-v) := by
    have hd : ENNReal.ofReal (vertexDeficit L β F u z v y) ≤ twoPoint L β (z-u) * twoPoint L β (y-v) := by
      unfold vertexDeficit
      apply (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (Auxiliary730.twoPointOff_ne_top L β F u z) (Auxiliary730.twoPointOff_ne_top L β F v y))]
      exact mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint ..) (Auxiliary227.twoPointOff_le_twoPoint ..)
    have hh : W (y-z) ≤ W (v-u) * W (z-u) * W (y-v) := by
      rw [show y-z = (v-u) + -(z-u) + (y-v) by abel]
      exact (hW _ _).trans (mul_le_mul' ((hW _ _).trans_eq (by rw [hn])) le_rfl)
    rw [ENNReal.ofReal_mul (hw _), ← congrFun he (y-z)]
    exact (mul_le_mul' hh hd).trans_eq (by unfold T; ring)
  refine lt_of_le_of_lt (tsum_le_tsum fun z => tsum_le_tsum (h z)) ?_
  simp_rw [ENNReal.tsum_mul_left, shift_sum T, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, shift_sum T]
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by rw [he]; exact ENNReal.ofReal_ne_top) ht) ht).lt_top

-- Extend both exterior site sums by zero to compare the two domains.
private theorem ct_value (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z) (F : Shape) (b c : Site)
    (hm : ∀ u v, mass w (vertexDeficit L β F) u v < ⊤) :
    let t := total L b c (mass w (vertexDeficit L β F))
    ct L β w F b c = (t.toReal : ℂ) ∧ t ≠ ⊤ := by
  let f := mass w (vertexDeficit L β F)
  let k (u v : Site) := ENNReal.ofReal (interaction L (u-b) * interaction L (v-c)) * f u v
  have hz (u v : Site) (h : u ∈ F ∨ v ∈ F) : k u v = 0 := by simp [k, f, mass, Auxiliary555.vd_eq_zero h]
  have e : (∑' (u : {x : Site // x ∉ F}) (v : {x : Site // x ∉ F}), k u v) = total L b c f := by
    simp_rw [show ∀ u, (∑' v : {x : Site // x ∉ F}, k u v) = ∑' v, k u v from
      fun u => Auxiliary555.tsum_sub_eq F _ (fun _ h => hz u _ (.inr h))]
    rw [Auxiliary555.tsum_sub_eq F (fun u => ∑' v, k u v) (fun _ h => tsum_eq_zero_iff.mpr fun _ => hz _ _ (.inl h))]
    simp only [k, total, ENNReal.ofReal_mul (Bridge.interaction_nonneg ..)]
  dsimp only
  rw [← e]
  exact ⟨Auxiliary730.contracted_eq L β w hw F (Auxiliary47.vertexDeficit_nonneg L β F) hm b c,
    Auxiliary730.contact_ne_top L F b c f fun u v => (hm u v).ne⟩

private theorem label_kernel (hβ : (β : ℝ≥0∞) < criticalIntensity L) (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hm : ∀ F u v, mass w (vertexDeficit L β F) u v < ⊤) (F : Shape) (b c : Site) :
    ‖∫ ω, ∑' C : clustersOff F ω, ((mergeRate L F C.val).toReal : ℂ) *
      finLift (fun B => ct L β w F b c - ct L β w (F ∪ B) b c) C.val ∂percolationMeasure L β‖ₑ ≤
    row L β F (charge L (fun z => ENNReal.ofReal (w z)) b c (loss L β F)) := by
  refine row_norm _ _ _ fun C => ?_
  let t (U : Shape) := total L b c (mass w (vertexDeficit L β U))
  let a := total L b c (mass w (diff L β F C))
  have e : t F = a + t (F ∪ C) := by
    simp only [t, a, total, mass, ← tsum_add, ← mul_add]
    refine tsum_congr fun u => tsum_congr fun v => congrArg (_ * ·) (tsum_congr fun z => tsum_congr fun y => ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (hw _) (diff_nn hβ ..))
      (mul_nonneg (hw _) (Auxiliary47.vertexDeficit_nonneg ..)), ← mul_add, diff, loss, sub_add_cancel]
  have h := ct_value w hw F b c (hm F)
  have h' := ct_value w hw (F ∪ C) b c (hm _)
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top h.2 (le_self_add.trans_eq e.symm)
  rw [h.1, h'.1, reorder w hw]
  change ‖((t F).toReal : ℂ) - ((t (F ∪ C)).toReal : ℂ)‖ₑ ≤ a
  rw [e, ENNReal.toReal_add ha h'.2, Complex.ofReal_add, add_sub_cancel_right,
    Auxiliary581.norm_real_cast _ ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private abbrev PairTest := Config → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞

private def contact (L : ℕ) (f : PairTest) (ω : Config) (A F : Set Site) :=
  ∑' (b : A) (x : A) (c : F) (y : F),
    ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F b x c y

private def rawPair (L : ℕ) (β : ℝ≥0) (f : PairTest) := Auxiliary367.rows L β (contact L f)
private def pairNorm (L : ℕ) (β : ℝ≥0) (f : PairTest) :=
  rawPair L β f / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
private abbrev MeasTest (f : PairTest) :=
  ∀ A F b x c y, Measurable fun ω => f ω A F b x c y

private theorem pairNorm_mono (L : ℕ) (β : ℝ≥0) {f g : PairTest}
    (h : ∀ ω A F b x c y, f ω A F b x c y ≤ g ω A F b x c y) : pairNorm L β f ≤ pairNorm L β g := by
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _) _
  exact tsum_le_tsum fun F => tsum_le_tsum fun b => tsum_le_tsum fun x =>
    tsum_le_tsum fun c => tsum_le_tsum fun y => mul_le_mul' le_rfl (h ω _ F b x c y)

private theorem pairNorm_add (hb : (β : ℝ≥0∞) < criticalIntensity L) (f g : PairTest) (hf : MeasTest f) :
    pairNorm L β (fun ω A F b x c y => f ω A F b x c y + g ω A F b x c y) = pairNorm L β f + pairNorm L β g := by
  have hm (A F : Set Site) : Measurable fun ω => contact L f ω A F :=
    Measurable.tsum fun b => Measurable.tsum fun x => Measurable.tsum fun c => Measurable.tsum fun y =>
      (hf A F b x c y).const_mul _
  unfold pairNorm rawPair
  rw [← ENNReal.add_div, ← Auxiliary537.rows_plus hb _ _ hm]
  congr 1
  exact congrArg (Auxiliary367.rows L β) (by funext ω A F; simp only [contact, mul_add, tsum_add])

private theorem pairNorm_mul (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (ha : a ≠ ⊤) (f : PairTest) :
    pairNorm L β (fun ω A F b x c y => a * f ω A F b x c y) = a * pairNorm L β f := by
  unfold pairNorm rawPair
  rw [mul_comm a, ← ENNReal.mul_div_right_comm, ← Auxiliary367.rows_mul _ ha]
  congr 1
  refine congrArg (Auxiliary367.rows L β) ?_
  funext ω A F
  simp only [contact, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by ac_rfl

-- The high moments control the product by its largest factor.
private theorem product_sq_le (X₁ X₂ W₁ W₂ : ℝ≥0∞) (hW₁ : 1 ≤ W₁)
    {a b p : ℕ} (hp : 2 * (a + b + 2) ≤ p) :
    (X₁ ^ a * X₂ ^ b * W₁ * W₂) ^ 2 ≤ X₁ ^ p + X₂ ^ p + (W₁ ^ p + W₂ ^ p) := by
  let K := max (max X₁ X₂) (max W₁ W₂)
  have hK := hW₁.trans ((le_max_left W₁ W₂).trans (le_max_right (max X₁ X₂) _))
  have h₁ : X₁ ≤ K := (le_max_left X₁ X₂).trans (le_max_left _ _)
  have h₂ : X₂ ≤ K := (le_max_right X₁ X₂).trans (le_max_left _ _)
  have h₃ : W₁ ≤ K := (le_max_left W₁ W₂).trans (le_max_right _ _)
  have h₄ : W₂ ≤ K := (le_max_right W₁ W₂).trans (le_max_right _ _)
  calc
    _ ≤ (K ^ a * K ^ b * K * K) ^ 2 := by gcongr
    _ = K ^ (2 * (a + b + 2)) := by
      simp only [← pow_add, ← pow_succ, ← pow_mul]
      congr 1
      omega
    _ ≤ K ^ p := pow_le_pow_right' hK hp
    _ = max (max (X₁ ^ p) (X₂ ^ p)) (max (W₁ ^ p) (W₂ ^ p)) := by
      simp only [K, (pow_left_mono p : Monotone fun x : ℝ≥0∞ => x ^ p).map_max]
    _ ≤ _ := max_le (max_le (le_self_add.trans le_self_add) (le_add_self.trans le_self_add))
      (max_le (le_self_add.trans le_add_self) (le_add_self.trans le_add_self))

private theorem product_young (Y T r : ℝ≥0∞) (hr₀ : r ≠ 0) (hr₁ : r ≠ ⊤) :
    Y * T ≤ r⁻¹ * Y ^ 2 + r * T ^ 2 := by
  have hp : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := ENNReal.young_inequality Y (r * T) hp
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h
  have ht : Y * (r * T) ≤ Y ^ 2 + (r * T) ^ 2 :=
    h.trans (add_le_add
      ((ENNReal.div_le_div_left (show 1 ≤ ENNReal.ofReal 2 by norm_num) _).trans_eq (div_one _))
      ((ENNReal.div_le_div_left (show 1 ≤ ENNReal.ofReal 2 by norm_num) _).trans_eq (div_one _)))
  have he := ENNReal.mul_inv_cancel hr₀ hr₁
  calc
    _ = r⁻¹ * (Y * (r * T)) := by
      rw [show r⁻¹ * (Y * (r * T)) = (r * r⁻¹) * (Y * T) by ac_rfl, he, one_mul]
    _ ≤ r⁻¹ * (Y ^ 2 + (r * T) ^ 2) := mul_le_mul' le_rfl ht
    _ = _ := by
      rw [mul_add, mul_pow, show r⁻¹ * (r ^ 2 * T ^ 2) = (r * r⁻¹) * (r * T ^ 2) by
        rw [pow_two]; ac_rfl, he, one_mul]

private theorem pair_product_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (Y X₁ X₂ W₁ W₂ : PairTest)
    (hY : MeasTest Y) (hX₁ : MeasTest X₁) (hX₂ : MeasTest X₂)
    (hW₁ : MeasTest W₁)
    (hone : ∀ ω A F b x c y, 1 ≤ W₁ ω A F b x c y)
    {a b p : ℕ} (hp : 2 * (a + b + 2) ≤ p)
    {CY CX CW r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr₁ : r ≠ ⊤)
    (hMY : pairNorm L β (fun ω A F b x c y => Y ω A F b x c y ^ 2) ≤ CY)
    (hMX : pairNorm L β (fun ω A F b x c y => X₁ ω A F b x c y ^ p) +
      pairNorm L β (fun ω A F b x c y => X₂ ω A F b x c y ^ p) ≤ CX)
    (hMW : pairNorm L β (fun ω A F b x c y => W₁ ω A F b x c y ^ p) +
      pairNorm L β (fun ω A F b x c y => W₂ ω A F b x c y ^ p) ≤ CW) :
    pairNorm L β (fun ω A F i x c y =>
      Y ω A F i x c y * (X₁ ω A F i x c y ^ a * X₂ ω A F i x c y ^ b *
        W₁ ω A F i x c y * W₂ ω A F i x c y)) ≤ r⁻¹ * CY + r * (CX + CW) := by
  let S := fun ω A F i x c y => Y ω A F i x c y ^ 2
  let N₁ := fun ω A F i x c y => X₁ ω A F i x c y ^ p
  let N₂ := fun ω A F i x c y => X₂ ω A F i x c y ^ p
  let U₁ := fun ω A F i x c y => W₁ ω A F i x c y ^ p
  let U₂ := fun ω A F i x c y => W₂ ω A F i x c y ^ p
  calc
    _ ≤ pairNorm L β (fun ω A F i x c y => r⁻¹ * S ω A F i x c y +
        r * (N₁ ω A F i x c y + N₂ ω A F i x c y +
          (U₁ ω A F i x c y + U₂ ω A F i x c y))) := by
      refine pairNorm_mono _ _ fun ω A F i x c y => (product_young _ _ r hr₀ hr₁).trans ?_
      exact add_le_add le_rfl (mul_le_mul' le_rfl
        (product_sq_le _ _ _ _ (hone ω A F i x c y) hp))
    _ ≤ _ := by
      rw [pairNorm_add hb _ _ (fun A F i x c y => ((hY A F i x c y).pow_const _).const_mul _),
        pairNorm_mul _ _ _ (ENNReal.inv_ne_top.mpr hr₀), pairNorm_mul _ _ _ hr₁,
        pairNorm_add hb (fun ω A F i x c y => N₁ ω A F i x c y + N₂ ω A F i x c y) _ (fun A F i x c y =>
          ((hX₁ A F i x c y).pow_const _).add ((hX₂ A F i x c y).pow_const _)),
        pairNorm_add hb N₁ N₂ (fun A F i x c y => (hX₁ A F i x c y).pow_const _),
        pairNorm_add hb U₁ U₂ (fun A F i x c y => (hW₁ A F i x c y).pow_const _)]
      exact add_le_add (mul_le_mul' le_rfl hMY) (mul_le_mul' le_rfl (add_le_add hMX hMW))

-- Keep the residual rate and both pivotal multiplicities after switching.
private def pairWeight (L : ℕ) (W : Site → ℝ≥0∞) (i j : ℕ) : PairTest :=
  fun ω A F b x c y => mergeRate L A F * ((pivotalDist ω b x).choose i : ℝ≥0∞) *
    ((pivotalDist ω c y).choose j : ℝ≥0∞) * W (b-y)

private theorem contact_fin (L : ℕ) (f : PairTest) (ω : Config) (A F : Shape) :
    contact L f ω A F = ∑ b ∈ A, ∑ x ∈ A, ∑ c ∈ F, ∑ y ∈ F,
      ENNReal.ofReal (interaction L (c-x)) * f ω A F b x c y := by
  let g (b x c y : Site) := ENNReal.ofReal (interaction L (c-x)) * f ω A F b x c y
  unfold contact
  erw [Finset.tsum_subtype A (fun b => ∑' (x : (A : Set Site)) (c : (F : Set Site)) (y : (F : Set Site)), g b x c y)]
  refine Finset.sum_congr rfl fun b _ => ?_
  erw [Finset.tsum_subtype A (fun x => ∑' (c : (F : Set Site)) (y : (F : Set Site)), g b x c y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [Finset.tsum_subtype F (fun c => ∑' y : (F : Set Site), g b x c y)]
  exact Finset.sum_congr rfl fun c _ => Finset.tsum_subtype F (g b x c)

private def extRow (L : ℕ) (F : Shape) (f : Shape → ℝ≥0∞) (ω : Config) :=
  ∑' C : clustersOff F ω, mergeRate L F C.val * finLift f C.val

-- The seed pivotal count is unchanged under resampling the exterior.
private theorem replace_row (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (p : ℕ → ℝ≥0∞) (f : Site → Site → Shape → ℝ≥0∞) :
    rootBracket L β (fun ω => finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
      p (pivotalDist ω b c) * row L β F (f b c)) =
    rootBracket L β (fun ω => finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
      p (pivotalDist ω b c) * extRow L F (f b c) ω) := by
  have hm (b c : Site) : Measurable fun ω => p (pivotalDist ω b c) :=
    (measurable_of_countable p).comp (Auxiliary107.pivotalDist_measurable b c)
  have hg (F : Shape) (b c : Site) : Measurable (extRow L F (f b c)) := Auxiliary1100.off_meas F L _
  rw [Auxiliary1300.expand_root hb _ (fun F b c ω => p (pivotalDist ω b c) * row L β F (f b c))
        (fun _ b c => (hm b c).mul_const _) (fun _ _ _ => finLift_coe ..),
      Auxiliary1300.expand_root hb _ (fun F b c ω => p (pivotalDist ω b c) * extRow L F (f b c) ω)
        (fun F b c => (hm b c).mul (hg F b c)) (fun _ _ _ => finLift_coe ..)]
  refine tsum_congr fun F => congrArg (· / _) (Finset.sum_congr rfl fun b hb' =>
    Finset.sum_congr rfl fun c _ => ?_)
  let S := {ω : Config | cluster ω 0 = (F : Set Site)}
  have hS : MeasurableSet S := measurableSet_cluster_eq 0 _
  have hi (ω : Config) : S.indicator (fun η => p (pivotalDist η b c)) ω =
      S.indicator (fun η => p (pivotalDist η b c)) (Auxiliary538.openAt F ω) := by
    have ha : ∀ e, Auxiliary538.meets F e → ω e = Auxiliary538.openAt F ω e := fun e he => by simp [Auxiliary538.openAt, he]
    have he : ω ∈ S ↔ Auxiliary538.openAt F ω ∈ S :=
      ⟨Auxiliary538.cluster_eq_of_agree ha, Auxiliary538.cluster_eq_of_agree fun e h => (ha e h).symm⟩
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (he.mp h)]
      have hc : cluster ω 0 = (F : Set Site) := h
      rw [Auxiliary1300.piv_open c ((cluster_eq_of_mem (hc.symm ▸ (show b ∈ (F : Set Site) from hb') :
        b ∈ cluster ω 0)).trans hc)]
    · simp [h, mt he.mpr h]
  have hj (ω : Config) : extRow L F (f b c) ω = extRow L F (f b c) (closeAt F ω) :=
    tsum_congr_set_coe (fun A => mergeRate L F A * finLift (f b c) A)
      (show clustersOff F ω = clustersOff F (closeAt F ω) by unfold clustersOff; rw [Auxiliary538.closeAt_closeAt])
  rw [lintegral_mul_const _ (hm b c), show row L β F (f b c) =
    ∫⁻ ω, extRow L F (f b c) ω ∂percolationMeasure L β from rfl,
    ← lintegral_indicator hS, ← Auxiliary538.lintegral_mul_separated L β F ((hm b c).indicator hS)
      (hg F b c) hi hj, ← lintegral_indicator hS]
  exact lintegral_congr fun ω => by by_cases h : ω ∈ S <;> simp [h]

private theorem row_hit (hb : (β : ℝ≥0∞) < criticalIntensity L) (W : Site → ℝ≥0∞) (m : ℕ) :
    rootBracket L β (fun ω => finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
      ((pivotalDist ω b c).choose m : ℝ≥0∞) * row L β F (hits L W b c)) =
      2 * rawPair L β (pairWeight L W m 0) := by
  rw [replace_row hb (fun t => (t.choose m : ℝ≥0∞)) (hits L W)]
  unfold rawPair Auxiliary367.rows rootBracket
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr_ae ((Auxiliary538.ae_all_cluster_finite hb).mono fun ω hw => ?_)
  obtain ⟨F,hF⟩ := (hw 0).exists_finset_coe
  dsimp only
  rw [← hF, finLift_coe, ← mul_div_assoc]
  congr 1
  simp only [extRow, ← ENNReal.tsum_mul_left, ← Auxiliary271.tsum_fsum]
  rw [← Auxiliary538.clusters_ne_eq_clustersOff hF.symm]
  refine tsum_congr fun C => ?_
  rcases C with ⟨S,hS⟩
  obtain ⟨q,rfl⟩ := hS.1
  obtain ⟨B,hB⟩ := (hw q).exists_finset_coe
  simp only [← hB, finLift_coe, hits, mul_add, Finset.sum_add_distrib, two_mul, contact_fin, pairWeight,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  have eq (b c : Site) : ((pivotalDist ω b c).choose m : ℝ≥0∞) * (mergeRate L F B * hit L W c b B) =
      ∑ u ∈ B, ∑ z ∈ B, ENNReal.ofReal (interaction L (u-c)) *
        (mergeRate L F B * ((pivotalDist ω b c).choose m : ℝ≥0∞) * W (b-z)) := by
    simp only [hit, Auxiliary1300.W, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  simp_rw [eq]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    rw [Auxiliary1300.reverse_dist ω c b, eq]

private theorem scale_pair_bound (L : ℕ) (β : ℝ≥0) (i j : ℕ)
    (W : Site → ℝ≥0∞) {d : ℝ} (hd : 0 ≤ d)
    (hW : ∀ s t, W (s + t) ≤ W s * W t) (hneg : ∀ s, W (-s) = W s)
    (hbond : ∀ s, 0 < interaction L s → W s ≤ ENNReal.ofReal d)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (ha : 0 < switchingFactor L β) :
    ENNReal.ofReal (switchingFactor L β ^ (i+j)) * rawPair L β (pairWeight L W i j) ≤
    ENNReal.ofReal ((flowG L β * chiReal L β) ^ (i+j) * d *
      (flowG L β * chiReal L β) * (flowG L β * chiReal L β ^ 2)) *
      pairNorm L β (fun ω A F b x c y =>
        (mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)) *
          (ENNReal.ofReal ((pivotalDist ω b x : ℝ) / clockScale L β) ^ i * ENNReal.ofReal ((pivotalDist ω c y : ℝ) / clockScale L β) ^ j *
            W (x - b) * W (y - c))) := by
  let H := flowG L β * chiReal L β
  let N := flowG L β * chiReal L β ^ 2
  have hH : 0 < H := mul_pos hG hχ
  have hN : 0 < N := mul_pos hG (pow_pos hχ _)
  let S := switchingFactor L β
  let k := clockScale L β
  have hk : 0 < k := div_pos hH ha
  have he (m p : ℕ) : ENNReal.ofReal (S ^ m) * (p.choose m : ℝ≥0∞) ≤
      ENNReal.ofReal (H ^ m) * ENNReal.ofReal ((p : ℝ) / k) ^ m := by
    have hchoose : (p.choose m : ℝ) ≤ (p : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow p m
    rw [← ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg p) hk.le),
      ← ENNReal.ofReal_mul (pow_nonneg hH.le m)]
    rw [← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul (pow_nonneg ha.le m)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow, show H * ((p : ℝ) / k) = S * p by
      change H * ((p : ℝ) / (H / S)) = S * p
      field_simp, mul_pow]
    gcongr
  have hnorm (A F : Set Site) : mergeRate L A F =
      ENNReal.ofReal H * (mergeRate L A F / ENNReal.ofReal H) := by
    rw [mul_comm, ENNReal.div_mul_cancel ((ENNReal.ofReal_pos.mpr hH).ne') ENNReal.ofReal_ne_top]
  have hsplit (b x c y : Site) (h : 0 < interaction L (c - x)) :
      W (b - y) ≤ ENNReal.ofReal d * (W (x - b) * W (y - c)) := by
    rw [← neg_sub y b, hneg, show y - b = (x - b) + (c - x) + (y - c) by abel]
    exact ((hW _ _).trans (mul_le_mul' ((hW _ _).trans (mul_le_mul' le_rfl (hbond _ h))) le_rfl)).trans_eq
      (by ac_rfl)
  let R := ENNReal.ofReal (H ^ (i+j) * d * H)
  let f : PairTest := fun ω A F b x c y => (mergeRate L A F / ENNReal.ofReal H) *
    (ENNReal.ofReal ((pivotalDist ω b x : ℝ) / k) ^ i * ENNReal.ofReal ((pivotalDist ω c y : ℝ) / k) ^ j * W (x - b) * W (y - c))
  have hR : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc : ENNReal.ofReal (H ^ (i+j) * d * H * N) * pairNorm L β f =
      R * rawPair L β f := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ H ^ (i+j) * d * H)]
    unfold pairNorm
    change (R * ENNReal.ofReal N) * (rawPair L β f / ENNReal.ofReal N) = _
    rw [mul_assoc, mul_comm (ENNReal.ofReal N), ENNReal.div_mul_cancel
      ((ENNReal.ofReal_pos.mpr hN).ne') ENNReal.ofReal_ne_top]
  change _ ≤ ENNReal.ofReal (H ^ (i+j) * d * H * N) * pairNorm L β f
  rw [hc]
  unfold rawPair Auxiliary367.rows rootBracket
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ hR]
  refine lintegral_mono fun ω => ?_
  simp only [← mul_div_assoc]
  apply ENNReal.div_le_div_right
  unfold contact
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun F => tsum_le_tsum fun b => tsum_le_tsum fun x =>
    tsum_le_tsum fun c => tsum_le_tsum fun y => ?_
  by_cases h : 0 < interaction L (c.val - x.val)
  · dsimp only [f, R, pairWeight]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ H ^ (i+j) * d), ENNReal.ofReal_mul (by positivity : 0 ≤ H ^ (i+j))]
    have hp := mul_le_mul' (mul_le_mul' (he i (pivotalDist ω b x)) (he j (pivotalDist ω c y))) (hsplit b x c y h)
    have hu := mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal (interaction L (c.val - x.val))))
      (le_of_eq (hnorm (cluster ω 0) F.val))) hp
    rw [pow_add, pow_add, ENNReal.ofReal_mul (pow_nonneg ha.le _), ENNReal.ofReal_mul (pow_nonneg hH.le _)]
    convert hu using 1 <;> (try unfold S) <;> ring
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt h)]

private theorem assemble_powers {n m : ℕ} (hm : m + 1 = n) {G χ : ℝ}
    (hG : 0 < G) (D C E : ℝ) :
    (D * (C * χ)) * (2 * (((G * χ) ^ m * D * (G * χ) * (G * χ ^ 2)) * (E / Real.sqrt G))) =
      (2 * D ^ 2 * C * E) * χ ^ (n + 3) * G ^ ((n : ℝ) + 1 / 2) := by
  have hg : G ^ m * G ^ 2 = G ^ ((n : ℝ) + 1 / 2) * Real.sqrt G := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hG, ← pow_add, ← Real.rpow_natCast]
    congr 1
    push_cast
    have hn : (m : ℝ) + 1 = n := by exact_mod_cast hm
    linarith
  rw [mul_pow]
  calc
    _ = (2 * D ^ 2 * C * E) * (χ ^ m * χ ^ 4) * (G ^ m * G ^ 2) / Real.sqrt G := by ring
    _ = _ := by
      rw [← pow_add, show m + 4 = n + 3 by omega, hg, ← mul_assoc, mul_div_cancel_right₀ _
        (Real.sqrt_pos.mpr hG).ne']

private abbrev Tuple (n : ℕ) := Fin n → Shape
variable {n : ℕ} [NeZero n]
private def pathFn (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : Tuple n → Site → Site → ℂ) :=
  rootBracketComplex L β fun ω => finLift fun K =>
    ∑' A : {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω K},
      ((pathWeight L A.val).toReal : ℂ) * ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), k A.val b c

private def pathSum (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (f : Tuple n → ℝ≥0∞) :=
  rootBracket L β fun ω K =>
    ∑' A : {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω K}, f A.val

private theorem path_norm (L : ℕ) (β : ℝ≥0) (k : Tuple n → Site → Site → ℂ)
    (f : Tuple n → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ∀ A, ‖∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), k A b c‖ₑ ≤ a * f A) :
    ‖pathFn L β n k‖ₑ ≤ a * pathSum L β n (fun A => pathWeight L A * f A) := by
  let g (ω : Config) (K : Set Site) := ∑' A : {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω K},
    pathWeight L A.val * f A.val
  refine le_trans (b := rootBracket L β (fun ω K => a * g ω K)) (Auxiliary581.bracket_norm_le _ _ _ _ ?_) ?_
  · intro ω
    by_cases hK : (cluster ω 0).Finite
    · obtain ⟨F, hF⟩ := hK.exists_finset_coe
      rw [← hF, finLift_coe]
      unfold g
      rw [← ENNReal.tsum_mul_left]
      refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun A => ?_
      rw [eNorm_mul, Auxiliary581.norm_real_cast _ ENNReal.toReal_nonneg, mul_left_comm a]
      exact mul_le_mul' ENNReal.ofReal_toReal_le (h A.val)
    · simp [finLift, hK]
  · unfold rootBracket
    simp_rw [mul_div_assoc]
    rw [lintegral_const_mul' _ _ ha]
    exact le_rfl

private theorem sum_norm (F B : Shape) (k : Site → Site → ℂ) (f : Site → Site → ℝ≥0∞)
    (a : ℝ≥0∞) (h : ∀ b c, ‖k b c‖ₑ ≤ a * f b c) :
    ‖∑ b ∈ F, ∑ c ∈ B, k b c‖ₑ ≤ a * ∑ b ∈ F, ∑ c ∈ B, f b c := by
  simp only [Finset.mul_sum]
  exact (eNorm_sum_le ..).trans (Finset.sum_le_sum fun b _ =>
    (eNorm_sum_le ..).trans (Finset.sum_le_sum fun c _ => h b c))

private theorem label_norm (L : ℕ) (β : ℝ≥0) (w : Site → ℝ) (ψ : Shape → Site → Site → ℝ≥0∞)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ∀ F b c,
      ‖∫ ω, ∑' C : clustersOff F ω, ((mergeRate L F C.val).toReal : ℂ) *
        finLift (fun B => ct L β w F b c - ct L β w (F ∪ B) b c) C.val ∂percolationMeasure L β‖ₑ ≤ a * ψ F b c) :
    ‖labelledDomainLoss L β (fun z => (w z : ℂ)) (fun _ => 1)‖ₑ ≤
    a * rootBracket L β (fun _ => finLift fun F => ∑ b ∈ F, ∑ c ∈ F, ψ F b c) := by
  unfold labelledDomainLoss
  let g := finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, ψ F b c)
  refine le_trans (b := rootBracket L β (fun _ K => a * g K)) (Auxiliary581.bracket_norm_le _ _ _ _ ?_) ?_
  · intro ω
    by_cases hK : (cluster ω 0).Finite
    · obtain ⟨F, hF⟩ := hK.exists_finset_coe
      simp only [← hF, g, finLift_coe, one_mul]
      exact sum_norm F F _ _ _ (h F)
    · simp [finLift, g, hK]
  · unfold rootBracket
    simp_rw [mul_div_assoc]
    rw [lintegral_const_mul' _ _ ha]

private def ends (W : Site → ℝ≥0∞) (A : Tuple n) :=
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), W (b-c)

private def chordKernel (L : ℕ) (β : ℝ≥0) (w : Site → ℝ) (A : Tuple n) (b c : Site) :=
  ∑' (u : {x : Site // x ∉ pathUnion A}) (v : {x : Site // x ∉ pathUnion A}),
    (interaction L (u.val-b) : ℂ) * (interaction L (v.val-c) : ℂ) *
      ((∑' z, ∑' y, (w (y-z) : ℂ) * (vertexDeficit L β (pathUnion A) u z v y : ℂ)) *
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ((mergeRate L (A i) (A j)).toReal : ℂ)))

private theorem chord_norm (n : ℕ) [NeZero n] (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z)
    (W : Site → ℝ≥0∞) (he : W = fun z => ENNReal.ofReal (w z))
    (hW : ∀ x y, W (x+y) ≤ W x * W y) (hn : ∀ x, W (-x) = W x) {s d : ℝ}
    (hs : (∑' z, twoPoint L β z * W z) ≤ ENNReal.ofReal s)
    (hJ : (∑' z, ENNReal.ofReal (interaction L z) * W z) ≤ ENNReal.ofReal d) :
    ‖pathFn L β n (chordKernel L β w)‖ₑ ≤ ENNReal.ofReal s ^ 2 * ENNReal.ofReal d ^ 2 *
      pathSum L β n (fun A => pathWeight L A * ends W A * Auxiliary1100.chords L A) := by
  simp only [mul_assoc (pathWeight L _)]
  refine path_norm L β _ (fun A => ends W A * Auxiliary1100.chords L A) (by finiteness) fun A => ?_
  rw [mul_comm (ends W A), ← mul_assoc]
  refine sum_norm _ _ _ (fun b c => W (b-c)) _ fun b c => ?_
  have hc : ‖∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ((mergeRate L (A i) (A j)).toReal : ℂ)‖ₑ ≤
      Auxiliary1100.chords L A :=
    (eNorm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (eNorm_sum_le ..).trans
      (Finset.sum_le_sum fun j _ => by rw [Auxiliary581.norm_real_cast _ ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le))
  rw [← neg_sub c b, hn]
  refine le_trans (Auxiliary581.contact_norm L (pathUnion A) b c _ W (A := ENNReal.ofReal s ^ 2 * Auxiliary1100.chords L A)
    hJ hW hn ?_) (le_of_eq (by ac_rfl))
  intro u v
  rw [eNorm_mul]
  exact (mul_le_mul' (Auxiliary581.deficit_norm L β _ _ _ w hw W he hW hn hs) hc).trans_eq (by ac_rfl)

private theorem chord_powers {m n : ℕ} (hm : m + 2 = n) {G χ : ℝ} (hG : 0 < G) (D C E : ℝ) :
    ((C * χ) ^ 2 * D ^ 2) * ((n : ℝ) ^ 2 * (((G * χ) ^ m * D * (G * χ) * (G * χ ^ 2)) * (E / Real.sqrt G))) =
      ((n : ℝ) ^ 2 * D ^ 3 * C ^ 2 * E) * χ ^ (n+3) * G ^ ((n : ℝ) - 1 / 2) := by
  have hg : G ^ m * G ^ 2 = G ^ ((n : ℝ) - 1 / 2) * Real.sqrt G := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hG, ← pow_add, ← Real.rpow_natCast, hm]
    congr 1
    ring
  rw [mul_pow G]
  calc
    _ = ((n : ℝ) ^ 2 * D ^ 3 * C ^ 2 * E) * (χ ^ m * χ ^ 5) * (G ^ m * G ^ 2) / Real.sqrt G := by ring
    _ = _ := by rw [← pow_add, show m + 5 = n + 3 by omega, hg, ← mul_assoc,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hG).ne']

private def PairBound (L : ℕ) (β : ℝ≥0) (W : Site → ℝ≥0∞) (n : ℕ) (d E : ℝ) : Prop :=
  ∀ i j : ℕ, i + j ≤ n - 1 →
    ENNReal.ofReal (switchingFactor L β ^ (i+j)) * rawPair L β (pairWeight L W i j) ≤
    ENNReal.ofReal ((flowG L β * chiReal L β) ^ (i+j) * d * (flowG L β * chiReal L β) *
      (flowG L β * chiReal L β ^ 2)) * ENNReal.ofReal (E / Real.sqrt (flowG L β))

private def seeded (L : ℕ) (β : ℝ≥0) (W : Site → ℝ≥0∞) (n : ℕ) :=
  ENNReal.ofReal (switchingFactor L β ^ (n-1)) *
    rootBracket L β (fun ω => finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
      ((pivotalDist ω b c).choose (n-1) : ℝ≥0∞) * row L β F (hits L W b c))

-- Both domain observables are dominated by the same positive seed bracket.
private theorem domain_estimates (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n]
    (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z) (W : Site → ℝ≥0∞) (he : W = fun z => ENNReal.ofReal (w z))
    (hW : ∀ x y, W (x+y) ≤ W x * W y) (hn : ∀ x, W (-x) = W x)
    {d C E : ℝ} (hd : 0 < d) (hC : 0 < C) (hE : 0 < E)
    (hs : (∑' z, twoPoint L β z * W z) ≤ ENNReal.ofReal (C * chiReal L β))
    (hJ : (∑' z, ENNReal.ofReal (interaction L z) * W z) ≤ ENNReal.ofReal d)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hi : ∀ F b c, DeletionBound L β F b c)
    (hpair : PairBound L β W n d E)
    (hcol : pathSum L β n (fun A => pathWeight L A *
      ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), row L β (pathUnion A) (hits L W b c)) = seeded L β W n) :
    let R := (2 * d ^ 2 * C * E) * chiReal L β ^ (n+3) * flowG L β ^ ((n : ℝ) + 1 / 2)
    (pathFn L β n (fun A => domainKernel L β w (pathUnion A))).re ≤ R ∧
    (n = 1 → (labelledDomainLoss L β (fun z => (w z : ℂ)) (fun _ => 1)).re ≤ R) := by
  intro R
  have hR : 0 ≤ R := by unfold R; positivity
  let a := ENNReal.ofReal (d * (C * chiReal L β))
  let ψ (F : Shape) (b c : Site) := row L β F (hits L W b c)
  have hk (F : Shape) (b c : Site) :
      row L β F (charge L (fun z => ENNReal.ofReal (w z)) b c (loss L β F)) ≤ a * ψ F b c := by
    rw [← he, show a = ENNReal.ofReal d * ENNReal.ofReal (C * chiReal L β) from ENNReal.ofReal_mul hd.le]
    exact budget hb hW hn hs hJ F b c (hi F b c)
  have hseed : a * seeded L β W n ≤ ENNReal.ofReal R := by
    rw [seeded, row_hit hb, mul_left_comm (ENNReal.ofReal _) 2]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hpair (n-1) 0 le_rfl))).trans_eq ?_
    unfold a R
    rw [Nat.add_zero, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity), assemble_powers (Nat.sub_add_cancel (show 1 ≤ n from NeZero.one_le)) hg]
  constructor
  · refine Auxiliary581.re_le_of_norm_le (le_trans ?_ hseed) hR
    rw [← hcol]
    exact path_norm L β _ (fun A => ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ψ (pathUnion A) b c)
      ENNReal.ofReal_ne_top fun A => sum_norm _ _ _ _ _ fun b c =>
        (domain_norm hb w hw _ b c).trans (hk _ b c)
  · intro h
    refine Auxiliary581.re_le_of_norm_le (le_trans ?_ hseed) hR
    simp only [seeded, h, Nat.sub_self, pow_zero, ENNReal.ofReal_one, Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact label_norm L β w ψ ENNReal.ofReal_ne_top fun F b c =>
      (label_kernel hb w hw (mass_finite w hw W he hW hn hs) F b c).trans (hk F b c)

private theorem restore_B {x C D χ G B r : ℝ} {k N : ℕ} (hk : k ≤ N) (hC : 0 ≤ C)
    (hD : C ≤ D) (hχ : 0 < χ) (hG : 0 < G) (hB : 1 / 2 ≤ B)
    (h : x ≤ C * χ ^ (N+3) * G ^ r) :
    x ≤ (2 ^ N * D) * χ ^ (N+3) * G ^ r * B ^ k := by
  have hp : 0 < B := by linarith
  refine h.trans ?_
  calc
    _ ≤ C * χ ^ (N+3) * G ^ r * (2 * B) ^ k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    _ = (2 ^ k * C) * χ ^ (N+3) * G ^ r * B ^ k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; norm_num

end
end Z6.Auxiliary582
