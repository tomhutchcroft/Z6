module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.ClockGeneratorLatticeIntegralIdentities
import all Z6.Proofs.ClockGeneratorLatticeIntegralIdentitiesAux
import all Z6.Proofs.ClockGeneratorNormalizedErrorBound
import all Z6.Proofs.ClockGeneratorNormalizedErrorBoundAux
import all Z6.Proofs.ClockGeneratorSeedMergerTerms
import all Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import all Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.CovarianceSign
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import all Z6.Common.FlowRatesContinuous

import all Z6.Proofs.LabelledRhsContinuity
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import all Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux

/-!
# Volume marks in the exterior generator
The two exterior roots are treated in order. We use polynomial shape sums for the squared root and
take the derivative with the roots reversed to retain the source in the order used by the volume
law.
-/

public section
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary1316
noncomputable section
open Classical Auxiliary545 Auxiliary629 Auxiliary671 Auxiliary633 Auxiliary1049
variable {L : ℕ} {β : ℝ≥0}

private abbrev K := Block → Site → Site → ℝ
private abbrev g (L : ℕ) (b : ℝ≥0) (k : ℕ+) (U : Block) := clockDeficit L b U 1 k
private def mass (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) := sz U * g L b 1 U a c + g L b 2 U a c
private def gx (L : ℕ) (b : ℝ≥0) := flowG L b * chiReal L b
private def gy (L : ℕ) (b : ℝ≥0) := flowG L b * M L b 2 * (1 + vRate L b / 3)
private def capV (L : ℕ) (b : ℝ≥0) := M L b 1 * M L b 1 + M L b 1 * M L b 2
private theorem cv (L : ℕ) (b : ℝ≥0) : 0 ≤ capV L b := by unfold capV; have := mp L b 1; have := mp L b 2; positivity
private theorem gp (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ+) (U : Block) (a c : Site) : 0 ≤ g L β k U a c := deficit_nonneg hb U a c k
private theorem gb (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ+) (U : Block) (a c : Site) :
    g L β k U a c ≤ M L β 1 * M L β k := deficit_bound hL le_rfl hb U 1 k a c
private theorem mpos (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) : 0 ≤ mass L β U a c :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gp hb ..)) (gp hb ..)
private theorem mb (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {U : Block} (hu : U.Nonempty) (a c : Site) :
    |mass L β U a c| ≤ capV L β * sz U := by
  rw [abs_of_nonneg (mpos hb ..), mass, capV,add_mul,mul_comm (sz U)]
  exact add_le_add (mul_le_mul_of_nonneg_right (gb hL hb ..) (Nat.cast_nonneg _))
    ((gb hL hb ..).trans (le_mul_of_one_le_right (mul_nonneg (mp ..) (mp ..)) (by exact_mod_cast hu.card_pos)))

private theorem flipP (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    {f h : Test} {i j : ℕ} (hf : ∀ X, ‖f X‖ ≤ sz X ^ i) (hh : ∀ X, ‖h X‖ ≤ sz X ^ j) :
    F L β U A B f h = F L β U B A h f := by
  have H := polynomialF (v := fun _ => β) hL hb le_rfl tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) tendsto_id U
  refine tendsto_nhds_unique (H A B hf hh).1 ((H B A hh hf).1.congr (fun s => ?_))
  rw [ftrunc,ftrunc,Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  simp only [dq,mul_sub,pair L β U B A Y X,mul_comm (q L β U B Y) (q L β U A X),mul_comm (h Y)]

private abbrev v (k : ℕ+) := Auxiliary1049.volumeTest k
private theorem vb (k : ℕ+) (X : Block) : ‖v k X‖ ≤ 1 * sz X ^ (k : ℕ) := by simpa using volumeTest_bound (k : ℕ) X
private theorem ib (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (c : Site) (k : ℕ+) (X : Block) :
    ‖inc L β U {c} (v k) X‖ ≤ 2 * M L β k := by
  have h (A) := (series hL hb le_rfl A {c} zero_le_one (vb k)).2
  simpa [sz,two_mul,inc] using! (norm_sub_le ..).trans (add_le_add (h U) (h (U ∪ X)))
private theorem ts (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U A : Block) (c : Site) (j k : ℕ+) :
    HasSum (fun X => (q L β U A X : ℂ) * test L β U {c} (v j) (v k) X) (F L β U A {c} (v j) (v k)) :=
  (series hL hb le_rfl U A (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mp L β k)) (k := j) (fun X => by
    rw [test,norm_mul,mul_comm]; exact mul_le_mul (ib hL hb U c k X) (volumeTest_bound _ X) (norm_nonneg _) (by have := mp L β k; positivity))).1
private theorem FS (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U A : Block) (c : Site) (j k : ℕ+) :
    F L β U A {c} (v j) (v k) = ∑ a ∈ A, F L β U {a} {c} (v j) (v k) := by
  refine (HasSum.congr_fun (hasSum_sum (s := A) fun a _ => ts hL hb U {a} c j k) ?_).tsum_eq
  intro X; simp only [q,ws L A X,ws L {_} X,wsum L X,Finset.sum_singleton,Complex.ofReal_mul,Complex.ofReal_sum,← Finset.sum_mul,← Finset.mul_sum]
private theorem fst (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U A B : Block) (k : ℕ+) :
    F L β U A B unitTest (v k) = T L β U B (fun Y => (w L A Y : ℂ) * v k Y) := by
  rw [flipP hL hb U A B (i := 1) (fun X => by simpa using smallOne X) (volumeTest_bound (k : ℕ))]
  refine tsum_congr fun Y => ?_; by_cases h : q L β U B Y = 0
  · simp [h]
  simp [test,inc,Tunit hb,Rsub L A (valid h).1,mul_comm]
private theorem attach (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) (k : ℕ+) :
    T L β (U ∪ X) X (v k) = ((offAttachMoment L β U X k).toReal : ℂ) := by
  rw [siteT hb _ _ _ (fun x _ => lint hb zero_le_one (vb k) _ _), Auxiliary1049.sites_tsum _ _ _ _ (by intro x hx; simp [hx])]
  erw [offAttachMoment, ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Auxiliary47.offMoment_lt_top hb _ _ _).ne),Complex.ofReal_tsum]
  exact tsum_congr fun x => by simp [v,ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..),integral_offMoment hb]

private abbrev att (L : ℕ) (b : ℝ≥0) (U X : Block) (k : ℕ+) := (offAttachMoment L b U X k).toReal
private theorem row1 (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) (c : Site) (k : ℕ+) :
    inside L β U (test L β U {c} (v 1) (v k)) X =
    F L β (U ∪ X) X {c} (v 1) (v k) + (att L β U X 1 : ℂ) * inc L β U {c} (v k) X + lastRow L β U {c} (v 1) (v k) X := by
  have h := (series hL hb le_rfl (U ∪ X) X zero_le_one (vb 1)).1
  have h' := (series hL hb le_rfl (U ∪ X) X (C := 2 * M L β k) (k := 1) (f := test L β (U ∪ X) {c} unitTest (v k))
    (by have := mp L β k; positivity) (fun Y => by rw [test,norm_mul,mul_comm,pow_one]; exact mul_le_mul (ib hL hb ..) (smallOne _) (norm_nonneg _) (by have := mp L β k; positivity))).1
  rw [← attach hb,lastRow,← fst hL hb]
  refine (HasSum.congr_fun (((ts hL hb (U ∪ X) X c 1 k).add (h.mul_right (inc L β U {c} (v k) X))).add (h'.mul_left (v 1 X))) ?_).tsum_eq
  intro Y; by_cases hy : q L β (U ∪ X) X Y = 0
  · simp [hy]
  have hd := (Finset.disjoint_union_right.mp (valid hy).1).2.symm
  simp only [test,unitTest,ite_eq_left (valid hy).2,inc,Finset.union_assoc,v,volumeTest,sz,Finset.card_union_of_disjoint hd]
  norm_num; ring
private theorem row2 (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) (c : Site) :
    inside L β U (test L β U {c} (v 2) (v 1)) X =
    F L β (U ∪ X) X {c} (v 2) (v 1) + 2 * (sz X : ℂ) * F L β (U ∪ X) X {c} (v 1) (v 1) +
    ((2 * sz X * att L β U X 1 + att L β U X 2 : ℝ) : ℂ) * inc L β U {c} (v 1) X + lastRow L β U {c} (v 2) (v 1) X := by
  have h (k) := (series hL hb le_rfl (U ∪ X) X zero_le_one (vb k)).1
  have hv : Small (v 1) := fun Y => by simpa using! volumeTest_bound 1 Y
  have h' := (series hL hb le_rfl (U ∪ X) X (by unfold sz; have := mp L β 1; positivity) (test_b hL hb le_rfl (U ∪ X) {c} smallOne hv)).1
  rw [Complex.ofReal_add,Complex.ofReal_mul,← attach hb,← attach hb,lastRow,← fst hL hb]
  refine (HasSum.congr_fun ((((ts hL hb (U ∪ X) X c 2 1).add ((ts hL hb (U ∪ X) X c 1 1).mul_left (2 * (sz X : ℂ)))).add
    ((((h 1).mul_left ((2 * sz X : ℝ) : ℂ)).add (h 2)).mul_right (inc L β U {c} (v 1) X))).add (h'.mul_left (v 2 X))) ?_).tsum_eq
  intro Y; by_cases hy : q L β (U ∪ X) X Y = 0
  · simp [hy]
  have hd := (Finset.disjoint_union_right.mp (valid hy).1).2.symm
  simp only [test,unitTest,ite_eq_left (valid hy).2,inc,Finset.union_assoc,v,volumeTest,sz,Finset.card_union_of_disjoint hd]
  norm_num; ring

private def J (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) (k : ℕ+) (f : Block → ℝ) :=
  F L b U {a} {c} (fun X => (f X : ℂ)) (v k)
private def ch (L : ℕ) (b : ℝ≥0) (U : Block) (f : Block → ℝ) (k : ℕ+) (x y : Site) (ω : Config) :=
  finLift (fun X => f X * momentDeletionIncrement L b U X k y) (clusterOff U ω x)
private theorem ch_int (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (k : ℕ+) (x y : Site)
    {C : ℝ} {d : ℕ} {f : Block → ℝ} (hc : 0 ≤ C) (h : ∀ X, |f X| ≤ C * sz X ^ d) :
    Integrable (ch L β U f k x y) (percolationMeasure L β) := by
  refine lint hb (mul_nonneg hc (mp L β k)) (k := d) (fun X => ?_) _ _
  have hn : 0 ≤ momentDeletionIncrement L β U X k y := sub_nonneg.mpr (ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hb U k y).ne (Auxiliary558.offMoment_union_le ..))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn,mul_right_comm C]
  exact mul_le_mul (h X) ((sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (volumeMoment_lt_top hb _).ne (offMoment_bound le_rfl U k y))) hn ((abs_nonneg _).trans (h X))
private theorem js (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) (k : ℕ+)
    {C : ℝ} {d : ℕ} {f : Block → ℝ} (hc : 0 ≤ C) (h : ∀ X, |f X| ≤ C * sz X ^ d) :
    HasSum (fun X => (q L β U {a} X : ℂ) * ((f X : ℂ) * inc L β U {c} (v k) X)) (J L β U a c k f) ∧
    (J L β U a c k f).re ≤ (C * (2 * M L β k)) * M L β d := by
  have ht := series hL hb le_rfl U {a} (C := C * (2 * M L β k)) (k := d)
    (f := test L β U {c} (fun X => (f X : ℂ)) (v k)) (by have := mp L β k; positivity) (fun X => by
      rw [test,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_right_comm C]
      exact mul_le_mul (h X) (ib hL hb ..) (norm_nonneg _) ((abs_nonneg _).trans (h X)))
  exact ⟨ht.1,(Complex.re_le_norm _).trans (by simpa only [sz,Finset.card_singleton,Nat.cast_one,one_mul] using! ht.2)⟩
private theorem je (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) (k : ℕ+)
    {C : ℝ} {d : ℕ} {f : Block → ℝ} (hc : 0 ≤ C) (h : ∀ X, |f X| ≤ C * sz X ^ d) :
    (J L β U a c k f).re = F18.contactSum L U a c (fun x y => ∫ ω, ch L β U f k x y ω ∂percolationMeasure L β) := by
  have hi (x : Site) : Integrable (fun ω => finLift (test L β U {c} (fun X => (f X : ℂ)) (v k)) (clusterOff U ω x)) (percolationMeasure L β) := by
    have H := integrable_finsetSum (sites L U {c}) fun y _ => ((ch_int hb U k x y hc h).ofReal.const_mul (attachWeight L {c} y : ℂ))
    refine H.congr (ae_of_all _ fun ω => ?_)
    simp only [ch,finLift,test,v,inc_volume hb,Finset.mul_sum]; split <;> simp [mul_left_comm]
  rw [J,F,siteT hb _ _ _ (fun x _ => hi x),Auxiliary1049.sites_tsum _ _ _ _ (by intro x hx; simp [hx])]
  suffices (∑' x : {x : Site // x ∉ U}, (attachWeight L {a} x : ℂ) * ∫ ω, finLift (test L β U {c} (fun X => (f X : ℂ)) (v k)) (clusterOff U ω x) ∂percolationMeasure L β) =
      (F18.contactSum L U a c (fun x y => ∫ ω, ch L β U f k x y ω ∂percolationMeasure L β) : ℂ) by rw [this,Complex.ofReal_re]
  rw [F18.contactSum,Complex.ofReal_tsum]; refine tsum_congr fun x => ?_
  have H (ω : Config) : finLift (test L β U {c} (fun X => (f X : ℂ)) (v k)) (clusterOff U ω x) =
      ∑ y ∈ sites L U {c}, (attachWeight L {c} y : ℂ) * (ch L β U f k x y ω : ℂ) := by
    simp only [ch,finLift,test,v,inc_volume hb,Finset.mul_sum]; split <;> simp [mul_left_comm]
  simp_rw [H]; rw [integral_finsetSum _ (fun y _ => (ch_int hb U k x y hc h).ofReal.const_mul _),Auxiliary1049.sites_tsum _ _ _ _ (by intro y hy; simp [hy]),← tsum_mul_left,Complex.ofReal_tsum]
  exact tsum_congr fun y => by simp [integral_const_mul,integral_complex_ofReal,attachWeight,mul_assoc]

private def s2 (L : ℕ) (b : ℝ≥0) (U X : Block) := att L b U X 2 - gy L b * sz X
private def z (L : ℕ) (b : ℝ≥0) (U X : Block) := 2 * sz X * clockSigmaOne L b U X + clockSigmaTwo L b U X
private def r (L : ℕ) (b : ℝ≥0) (U X : Block) := 2 * sz X * sig L b U X + s2 L b U X
private def D (L : ℕ) (b : ℝ≥0) := 2 * M L b 1 + |gx L b|
private def E (L : ℕ) (b : ℝ≥0) := 2 * D L b + (2 * M L b 2 + |gy L b|)
private theorem dp (L : ℕ) (b : ℝ≥0) : 0 ≤ D L b := by unfold D; have := mp L b 1; positivity
private theorem ep (L : ℕ) (b : ℝ≥0) : 0 ≤ E L b := by unfold E; have := mp L b 2; have := dp L b; positivity

private theorem s2_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) :
    |s2 L β U X| ≤ clockSigmaTwo L β U X ∧ clockSigmaTwo L β U X ≤ (2 * M L β 2 + |gy L β|) * sz X := by
  have h := Auxiliary49.attachMoment_le hL β X 2; have hf := ENNReal.mul_ne_top (ENNReal.natCast_ne_top X.card) (volumeMoment_lt_top hb 2).ne
  have h1 := ENNReal.toReal_mono hf h; rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at h1
  have h2 : (offAttachMoment L β U X 2).toReal ≤ (attachMoment L β X 2).toReal := by
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top hf h)
    let e : {x : Site // x ∉ U ∪ X} → {x : Site // x ∉ X} :=
      fun x => ⟨x, fun hx => x.2 (Finset.mem_union_right _ hx)⟩
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective
      (show Function.Injective e from fun _ _ h => Subtype.ext (congrArg (fun z : {x : Site // x ∉ X} => z.val) h))
      (fun x => ENNReal.ofReal (attachWeight L X x) * offMoment L β X 2 x))
    exact tsum_le_tsum fun x => mul_le_mul' le_rfl (by have H := Auxiliary558.offMoment_union_le L β X U 2 x; rw [Finset.union_comm X] at H;exact H)
  unfold s2 att clockSigmaTwo sz M; dsimp only; have hi := abs_sub ((attachMoment L β X 2).toReal) (gy L β * X.card)
  rw [abs_of_nonneg ENNReal.toReal_nonneg,abs_mul _ (X.card : ℝ),abs_of_nonneg (Nat.cast_nonneg X.card : (0:ℝ) ≤ _)] at hi; unfold gy M at hi ⊢; constructor
  · exact abs_le.mpr ⟨by linarith [neg_le_abs ((attachMoment L β X 2).toReal -
      flowG L β * (volumeMoment L β 2).toReal * (1 + vRate L β / 3) * X.card)], by linarith [le_abs_self ((attachMoment L β X 2).toReal -
      flowG L β * (volumeMoment L β 2).toReal * (1 + vRate L β / 3) * X.card)]⟩
  linarith [show 0 ≤ (offAttachMoment L β U X 2).toReal from ENNReal.toReal_nonneg]

private theorem rz (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) :
    |r L β U X| ≤ z L β U X ∧ z L β U X ≤ E L β * sz X ^ 2 := by
  have hn := sz_nonneg X; have h : sz X ≤ sz X ^ 2 := by unfold sz; exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) X.card
  have h1 := sig_le hL hb U X; have h2 := s2_le hL hb U X
  constructor
  · refine (abs_add_le ..).trans (add_le_add ?_ h2.1)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * sz X)]; exact mul_le_mul_of_nonneg_left h1.1 (by positivity)
  unfold z E; rw [add_mul]; refine add_le_add ?_ (h2.2.trans (mul_le_mul_of_nonneg_left h (by have := mp L β 2; positivity)))
  exact (mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 2 * sz X by positivity)).trans_eq (by unfold D gx; ring)

private def cost2 (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  F18.rootErrors L b U a c (fun X y => clockSigmaOne L b U X * momentDeletionIncrement L b U X 2 y)
    (fun X x => z L b U X * momentDeletionIncrement L b U X 1 x)
private def err2 (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  (J L b U a c 2 (sig L b U)).re + (J L b U c a 1 (r L b U)).re
private def cap2 (L : ℕ) (b : ℝ≥0) := D L b * (2 * M L b 2) * M L b 1 + E L b * (2 * M L b 1) * M L b 2
private theorem rootBound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    |err2 L β U a c| ≤ cost2 L β U a c ∧ cost2 L β U a c ≤ cap2 L β := by
  have h1 X : |clockSigmaOne L β U X| ≤ D L β * sz X ^ 1 := by
    rw [pow_one,abs_of_nonneg ((abs_nonneg _).trans (sig_le hL hb U X).1)]; exact (sig_le hL hb U X).2
  have h2 X : |z L β U X| ≤ E L β * sz X ^ 2 := by
    rw [abs_of_nonneg ((abs_nonneg _).trans (rz hL hb U X).1)]; exact (rz hL hb U X).2
  have hJ (u t : Site) (k : ℕ+) {C : ℝ} {d : ℕ} {f l : Block → ℝ} (hc : 0 ≤ C)
      (hl : ∀ X, |l X| ≤ C * sz X ^ d) (hf : ∀ X, |f X| ≤ l X) :
      |(J L β U u t k f).re| ≤ (J L β U u t k l).re := by
    rw [je hb _ _ _ _ hc hl,je hb _ _ _ _ hc (fun X => (hf X).trans ((le_abs_self _).trans (hl X))),expand,expand]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun y _ => ?_))
    have hn := mul_nonneg (Bridge.interaction_nonneg L (x.val-u)) (Bridge.interaction_nonneg L (y.val-t))
    rw [abs_mul,abs_of_nonneg hn,← Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (ch_int hb U k x y hc hl) (ae_of_all _ fun ω => ?_)) hn
    unfold ch finLift; split
    · have hp (X) : 0 ≤ momentDeletionIncrement L β U X k y := sub_nonneg.mpr (ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hb U k y).ne (Auxiliary558.offMoment_union_le ..))
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _)]; exact mul_le_mul_of_nonneg_right (hf _) (hp _)
    simp
  have he : cost2 L β U a c = (J L β U a c 2 (clockSigmaOne L β U)).re + (J L β U c a 1 (z L β U)).re := by
    rw [cost2,F18.rootErrors,je hb _ _ _ _ (dp ..) h1,je hb _ _ _ _ (ep ..) h2,expand,expand,expand,Finset.sum_comm (s := neighbors L U c),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
    erw [integral_add (ch_int hb U 2 x y (dp ..) h1) (ch_int hb U 1 y x (ep ..) h2),mul_add,mul_comm (interaction L (y.val-c))]
  rw [he]; exact ⟨(abs_add_le ..).trans (add_le_add (hJ a c 2 (dp ..) h1 fun X => (sig_le hL hb U X).1) (hJ c a 1 (ep ..) h2 fun X => (rz hL hb U X).1)),
    add_le_add (js hL hb U a c 2 (dp ..) h1).2 (js hL hb U c a 1 (ep ..) h2).2⟩

private def Y (L : ℕ) (b : ℝ≥0) (U : Block) (c : Site) (X : Block) := ∑ a ∈ X, (mass L b (U ∪ X) a c + mass L b (U ∪ X) c a)
private def ap (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) := (T L b U {a} fun X => (Y L b U c X : ℂ)).re
private theorem yb (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (c : Site) (X : Block) :
    |Y L β U c X| ≤ (2 * (capV L β * (sz U + 1))) * sz X ^ 2 := by
  obtain rfl|hx := X.eq_empty_or_nonempty
  · simp [Y,sz]
  have hn : (U ∪ X).Nonempty := hx.mono Finset.subset_union_right
  have h : 1 ≤ sz X := by exact_mod_cast hx.card_pos
  have hh (a b) := (mb hL hb hn a b).trans (mul_le_mul_of_nonneg_left ((sz_union_le U X).trans
    (show sz U + sz X ≤ (sz U + 1) * sz X by nlinarith [sz_nonneg U])) (cv ..))
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun a _ => (abs_add_le ..).trans (add_le_add (hh a c) (hh c a))).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]; unfold sz;ring
private theorem gs (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) (j k : ℕ+) :
    HasSum (fun X => (q L β U {a} X : ℂ) * inside L β U (test L β U {c} (v j) (v k)) X)
      (gen L β U {a} (test L β U {c} (v j) (v k))) ∧
    HasSum (fun X => (q L β U {a} X : ℂ) * lastRow L β U {c} (v j) (v k) X) (cyc L β U {a} {c} (v j) (v k)) := by
  have := mp L β k; have := mp L β j
  have ht (X) : ‖test L β U {c} (v j) (v k) X‖ ≤ 2 * M L β k * sz X ^ (j : ℕ) := by
    rw [test,norm_mul,mul_comm]; exact mul_le_mul (ib hL hb ..) (volumeTest_bound _ X) (norm_nonneg _) (by positivity)
  refine ⟨(series hL hb le_rfl U {a} (by positivity) (insideBound hL hb le_rfl U (by positivity) ht)).1,
    (series hL hb le_rfl U {a} (mp L β k) (k := (j : ℕ)+1) (fun X => ?_)).1⟩
  have hs (Y) : ‖(w L X Y : ℂ) * v k Y‖ ≤ sz X * sz Y ^ (k : ℕ) :=
    (norm_mul ..).trans_le (mul_le_mul (wl hL X Y) (volumeTest_bound _ Y) (norm_nonneg _) (sz_nonneg _))
  rw [lastRow,norm_mul]; refine (mul_le_mul (volumeTest_bound _ X) (series hL hb le_rfl (U ∪ X) {c} (sz_nonneg X) hs).2
    (norm_nonneg _) (pow_nonneg (sz_nonneg _) _)).trans_eq ?_
  simp only [sz,Finset.card_singleton,Nat.cast_one,pow_succ]; ring
private abbrev side (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) (j k : ℕ+) :=
  gen L b U {a} (test L b U {c} (v j) (v k)) - cyc L b U {a} {c} (v j) (v k)
private theorem flip12 (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    F L β U {a} {c} (v 2) (v 1) = (g L β 2 U c a : ℂ) :=
  (flipP hL hb U {a} {c} (volumeTest_bound 2) (volumeTest_bound 1)).trans (deficit_eq hL hb U c a 2)
private theorem sym1 (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    g L β 1 U c a = g L β 1 U a c := by
  apply Complex.ofReal_injective; unfold g; rw [← deficit_eq hL hb, ← deficit_eq hL hb]; exact flipP hL hb _ _ _ (volumeTest_bound 1) (volumeTest_bound 1)
private theorem sides (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    (side L β U a c 1 2).re + (side L β U a c 2 1).re + 2 * sz U * app L β U a c =
    ap L β U a c + gx L β * g L β 2 U a c + 2 * gx L β * g L β 2 U c a + gy L β * g L β 1 U a c +
      (J L β U a c 2 (sig L β U)).re + (J L β U a c 1 (r L β U)).re := by
  have hs (j k) := (gs hL hb U a c j k).1.sub (gs hL hb U a c j k).2
  have hh := (series hL hb le_rfl U {a} (C := 2 * (capV L β * (sz U + 1))) (k := 2)
    (f := fun X => (Y L β U c X : ℂ)) (by have := cv L β; have := sz_nonneg U; positivity) (by simpa using yb hL hb U c)).1
  have h1 := (js hL hb U a c 2 (dp L β) (d := 1) (fun X => by rw [pow_one];exact (sig_le hL hb U X).1.trans (sig_le hL hb U X).2)).1
  have h2 := (js hL hb U a c 1 (ep L β) (fun X => (rz hL hb U X).1.trans (rz hL hb U X).2)).1
  have h3 (j k) := ts hL hb U {a} c j k
  have h4 := (series hL hb le_rfl U {a} (mul_nonneg (mp L β 1) (mp L β 1)) (k := 1)
    (f := fun X => ((∑ y ∈ X, g L β 1 (U ∪ X) y c : ℝ) : ℂ)) (fun X => by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => gp hb ..),pow_one,mul_comm,sz,← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun _ _ => gb hL hb ..)).1
  have left := ((hs 1 2).add (hs 2 1)).add (h4.mul_left ((2 * sz U : ℝ) : ℂ))
  have right := (((((hh.add ((h3 1 2).mul_left (gx L β : ℂ))).add ((h3 2 1).mul_left ((2 * gx L β : ℝ) : ℂ))).add
    ((h3 1 1).mul_left (gy L β : ℂ))).add h1).add h2)
  have eq := left.unique (right.congr_fun (fun X => by
    by_cases hx : q L β U {a} X = 0
    · simp [hx]
    have hu : sz (U ∪ X) = sz U + sz X := by simp [sz,Finset.card_union_of_disjoint (valid hx).1.symm]
    rw [row1 hL hb,row2 hL hb,FS hL hb,FS hL hb,FS hL hb]
    simp only [Y,mass,hu,flip12 hL hb,show ∀ V u t k, F L β V {u} {t} (v 1) (v k) = (g L β k V u t : ℂ) from fun _ _ _ _ => deficit_eq hL hb ..,
      sym1 hL hb (U ∪ X) _ c,Finset.sum_add_distrib,← Finset.mul_sum,Complex.ofReal_sum,test,r,att,s2,sig,gx]
    norm_num [v,volumeTest,sz]; ring))
  rw [flip12 hL hb,show F L β U {a} {c} (v 1) (v 2) = (g L β 2 U a c : ℂ) from deficit_eq hL hb ..,
    show F L β U {a} {c} (v 1) (v 1) = (g L β 1 U a c : ℂ) from deficit_eq hL hb ..] at eq
  simpa only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul] using! congrArg Complex.re eq

private def dif (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) (X : Block) := mass L b U a c - mass L b (U ∪ X) a c
private def same (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) := F18.mergerError L b U (dif L b U a c)
private def penalty (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) (X : Block) :=
  sz X * F18.deficitChange L b U X 1 a c + F18.deficitChange L b U X 2 a c
private def costS (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  |(attachMoment L b U 1).toReal - gx L b * sz U| * g L b 1 U a c + F18.mergerError L b U (penalty L b U a c)
private theorem difb (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {U : Block} (hu : U.Nonempty) (a c : Site) (X : Block) :
    |dif L β U a c X| ≤ (capV L β * (2 * sz U + 1)) * sz X ^ 1 := by
  obtain rfl | hx := X.eq_empty_or_nonempty
  · simp [dif,sz]
  have h : 1 ≤ sz X := by exact_mod_cast hx.card_pos
  refine (abs_sub ..).trans ((add_le_add (mb hL hb hu a c) (mb hL hb (hu.mono Finset.subset_union_left) a c)).trans ?_)
  rw [← mul_add,mul_assoc,pow_one]; exact mul_le_mul_of_nonneg_left (by nlinarith [sz_union_le U X,sz_nonneg U]) (cv ..)
private theorem ms (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block)
    {C : ℝ} {d : ℕ} {f : Block → ℝ} (hc : 0 ≤ C) (h : ∀ X, |f X| ≤ C * sz X ^ d) :
    HasSum (fun X => q L β U U X * f X) (F18.mergerError L β U f) ∧ F18.mergerError L β U f ≤ C * (sz U * M L β d) := by
  have ht := series hL hb le_rfl U U (f := fun X => (f X : ℂ)) hc (by simpa using h)
  have he := eval_sites hL hb (le_refl U) hc (f := f) (by simpa using h)
  rw [(he.2 rfl).trans he.1.symm]
  exact ⟨by simpa using Complex.hasSum_re ht.1,(Complex.re_le_norm _).trans ht.2⟩

private theorem sameBound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {U : Block} (hu : U.Nonempty) (a c : Site) :
    |same L β U a c + gx L β * sz U * g L β 1 U a c| ≤ sz U * total L β U a c + costS L β U a c ∧
      costS L β U a c ≤ (D L β * (M L β 1 * M L β 1) + capV L β * M L β 1) * sz U := by
  have hc := cv L β; have hn := sz_nonneg U
  have hd (k : ℕ+) (X : Block) : F18.deficitChange L β U X k a c ≤ M L β 1 * M L β k :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (gp hb ..)).trans (gb hL hb ..),(sub_le_self _ (gp hb ..)).trans (gb hL hb ..)⟩
  have hr (X) : |penalty L β U a c X| ≤ capV L β * sz X ^ 1 := by
    obtain rfl|hx := X.eq_empty_or_nonempty
    · simp [penalty,F18.deficitChange,sz]
    unfold penalty F18.deficitChange; rw [abs_of_nonneg (add_nonneg (mul_nonneg (sz_nonneg _) (abs_nonneg _)) (abs_nonneg _)),pow_one,capV,add_mul,mul_comm (sz X)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hd 1 X) (sz_nonneg _)) ((hd 2 X).trans (le_mul_of_one_le_right (mul_nonneg (mp ..) (mp ..)) (by exact_mod_cast hx.card_pos)))
  have ht := ms hL hb U hc hr
  have ha := attach hb ∅ U 1
  have ha' : T L β U U (v 1) = ((attachMoment L β U 1).toReal : ℂ) := by unfold offAttachMoment at ha;rw [Finset.empty_union] at ha;exact ha
  have hw := (series hL hb le_rfl U U zero_le_one (vb 1))
  rw [ha'] at hw
  have H : HasSum (fun X => q L β U U X * sz X) (attachMoment L β U 1).toReal := by simpa [v,volumeTest] using Complex.hasSum_re hw.1
  have hA : |(attachMoment L β U 1).toReal - gx L β * sz U| ≤ D L β * sz U := by
    have H' := hw.2; rw [Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,one_mul] at H'
    refine (abs_sub ..).trans ?_; rw [abs_of_nonneg ENNReal.toReal_nonneg,abs_mul,abs_of_nonneg hn,D]
    change _ ≤ sz U * M L β 1 at H'; nlinarith only [H',mul_nonneg hn (mp L β 1)]
  refine ⟨?_,(add_le_add (mul_le_mul hA (gb hL hb ..) (gp hb ..) ((abs_nonneg _).trans hA)) ht.2).trans_eq (by norm_num;ring)⟩
  have he := (ms hL hb U (by positivity) (difb hL hb hu a c)).1.add (H.mul_right (g L β 1 U a c))
  have hs := ((ms hL hb U (mul_nonneg (mp L β 1) (mp L β 1)) (d := 0) (f := fun X => F18.deficitChange L β U X 1 a c)
    (fun X => by rw [pow_zero,mul_one,F18.deficitChange,abs_of_nonneg (abs_nonneg _)]; exact hd 1 X)).1.mul_left (sz U)).add ht.1
  have H' : |same L β U a c + (attachMoment L β U 1).toReal * g L β 1 U a c| ≤ sz U * total L β U a c + F18.mergerError L β U (penalty L β U a c) := by
    have hl (X : Block) : |q L β U U X * dif L β U a c X + q L β U U X * sz X * g L β 1 U a c| ≤
        sz U * (q L β U U X * F18.deficitChange L β U X 1 a c) + q L β U U X * penalty L β U a c X := by
      by_cases hx : q L β U U X = 0
      · simp [hx]
      rw [mul_assoc,← mul_add,abs_mul,abs_of_nonneg (qp ..),mul_left_comm,← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (qp ..)
      have hu' : sz (U ∪ X) = sz U + sz X := by simp [sz,Finset.card_union_of_disjoint (valid hx).1.symm]
      let d (k : ℕ+) := g L β k U a c - g L β k (U ∪ X) a c
      have heq : dif L β U a c X + sz X * g L β 1 U a c = sz U * d 1 + (sz X * d 1 + d 2) := by unfold dif mass d;rw [hu'];ring
      rw [heq]; exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul,abs_of_nonneg hn];rfl)
        ((abs_add_le ..).trans (add_le_add (by rw [abs_mul,abs_of_nonneg (sz_nonneg _)];rfl) le_rfl)))
    exact abs_le.mpr ⟨hasSum_le (fun X => (abs_le.mp (hl X)).1) hs.neg he,hasSum_le (fun X => (abs_le.mp (hl X)).2) he hs⟩
  have hf := abs_sub (same L β U a c + (attachMoment L β U 1).toReal * g L β 1 U a c)
    (((attachMoment L β U 1).toReal - gx L β * sz U) * g L β 1 U a c)
  rw [abs_mul,abs_of_nonneg (gp hb ..)] at hf
  unfold costS; rw [add_comm (|_| * _),← add_assoc]
  exact le_trans (le_of_eq (congrArg abs (by ring : same L β U a c + gx L β * sz U * g L β 1 U a c =
    same L β U a c + (attachMoment L β U 1).toReal * g L β 1 U a c - ((attachMoment L β U 1).toReal - gx L β * sz U) * g L β 1 U a c))) (hf.trans (add_le_add H' le_rfl))

private def toll (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  sz U * (cost L b U a c + total L b U a c) + (costS L b U a c + cost2 L b U a c)
private def rem (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  sz U * (charge L b U (sig L b U) a c + charge L b U (sig L b U) c a) + err2 L b U a c -
    (same L b U a c + gx L b * sz U * g L b 1 U a c)
private theorem toll_bounds (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Block, U.Nonempty → ∀ a c, |rem L β U a c| ≤ toll L β U a c ∧ toll L β U a c ≤ C * sz U ^ 2 := by
  let B := 2 * D L β * cap L β; let V := D L β * (M L β 1 * M L β 1) + capV L β * M L β 1
  have h₁ := dp L β; have h₂ := ep L β; have h₃ := cap_nonneg L β; have h₄ := cv L β; have h₅ := mp L β 1; have h₆ := mp L β 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hC : 0 ≤ cap2 L β := by unfold cap2; positivity
  refine ⟨B + cap L β + V + cap2 L β, by positivity, ?_⟩
  intro U hu a c; have h : 1 ≤ sz U := by exact_mod_cast hu.card_pos
  have hn := sz_nonneg U; have hh := cost_bounds hL hb U a c; have hj := rootBound hL hb U a c; have hs := sameBound hL hb hu a c
  constructor
  · refine (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add (b := sz U * cost L β U a c) ?_ hj.1)) hs.1).trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg hn]; exact mul_le_mul_of_nonneg_left hh.1 hn
    unfold toll; ring
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hh.2 (term_bound hb U a c).2) hn) (add_le_add hs.2 hj.2)).trans ?_
  change sz U * (B + sz U * cap L β) + (V * sz U + cap2 L β) ≤ _
  have hl := le_self_pow₀ h (by decide : 2 ≠ 0)
  nlinarith only [mul_le_mul_of_nonneg_left hl hB,mul_le_mul_of_nonneg_left hl hV,mul_le_mul_of_nonneg_left (h.trans hl) hC]
private theorem obsInt (hb : (β : ℝ≥0∞) < criticalIntensity L) {w : K} {φ : ℕ → ℝ} {C D : ℝ} {i j : ℕ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hw : ∀ U : Block, U.Nonempty → ∀ a c, |w U a c| ≤ C * sz U ^ i)
    (hφ : ∀ n, |φ n| ≤ D * (n : ℝ)^j) : Integrable (obs w φ) (percolationMeasure L β) := by
  let f : K := fun U a c => if U.Nonempty then w U a c else 0
  have hf U a c : |f U a c| ≤ C * sz U ^ i := by
    unfold f;split
    · exact hw U ‹_› a c
    rw [abs_zero]; exact mul_nonneg hc (pow_nonneg (sz_nonneg _) _)
  refine ((integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const (i+j+1)).aemeasurable
    (volumeMoment_lt_top hb _).ne).mul_const (C*D)).mono' (Auxiliary633.obs_meas ..).aestronglyMeasurable ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω; obtain ⟨U,hu⟩ := (hω 0).exists_finset_coe
  have hn : U.Nonempty := ⟨0,by rw [← Finset.mem_coe,hu];exact mem_cluster_self ..⟩
  simpa [obs,seedObservable,weighted,← hu,finLift_coe,f,hn,sz] using Auxiliary1049.obs_bound (le_refl ω) hu.symm hc hd hf hφ
private theorem remainder (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hφ : BddAbove (range fun N => |φ N|)) :
    Integrable (obs (rem L β) φ) (percolationMeasure L β) ∧
    |∫ ω, obs (rem L β) φ ω ∂percolationMeasure L β| ≤ (⨆ n, |φ n|) * clockRhoM L β := by
  obtain ⟨C,hc,hh⟩ := toll_bounds hL hb
  have hi := obsInt hb hc zero_le_one (w := toll L β) (φ := fun _ => 1) (j := 0) (fun U hu a c => by
    rw [abs_of_nonneg ((abs_nonneg _).trans (hh U hu a c).1)];exact (hh U hu a c).2) (by simp)
  have he : (∫ ω, obs (toll L β) (fun _ => 1) ω ∂percolationMeasure L β) = clockRhoM L β := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [obs,weighted,finLift]; split
    · simp only [toll,costS,mul_one,Finset.sum_add_distrib,← Finset.mul_sum]
      unfold F18.rhoHSeed; simp only [Finset.sum_add_distrib]; rfl
    simp
  have hm := hi.const_mul (⨆ n, |φ n|)
  have h : ∀ᵐ ω ∂percolationMeasure L β, ‖obs (rem L β) φ ω‖ ≤ (⨆ n, |φ n|) * obs (toll L β) (fun _ => 1) ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω; obtain ⟨U,hu⟩ := (hω 0).exists_finset_coe
    have hn : U.Nonempty := ⟨0,by rw [← Finset.mem_coe,hu];exact mem_cluster_self ..⟩
    simp only [obs,weighted,← hu,finLift_coe,Real.norm_eq_abs,abs_div,abs_of_nonneg ENNReal.toReal_nonneg,← mul_div_assoc,Finset.mul_sum,mul_one]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun c _ => ?_))
    rw [abs_mul,mul_comm]; exact mul_le_mul (le_ciSup hφ _) (hh U hn a c).1 (abs_nonneg _) ((abs_nonneg _).trans (le_ciSup hφ 0))
  have hc' := norm_integral_le_of_norm_le hm h; rw [integral_const_mul,he,Real.norm_eq_abs] at hc'
  exact ⟨hm.mono' (Auxiliary633.obs_meas ..).aestronglyMeasurable h,hc'⟩

private theorem rateDerivative {t : ℝ≥0} (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {w dw : ℝ≥0 → Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C C' D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hD : 0 ≤ D)
    (hw : ∀ a ≤ t, ∀ F x y, |w a F x y| ≤ C * sz F ^ d)
    (hdw : ∀ a ≤ t, ∀ F x y, |dw a F x y| ≤ C' * sz F ^ d)
    (hc : ∀ F x y, ContinuousOn (fun a => w a F x y) (Iic t))
    (hdc : ∀ F x y, ContinuousOn (fun a => dw a F x y) (Iic t))
    (hder : ∀ a ≤ t, 0 < a → ∀ F x y,
      HasDerivAt (fun z : ℝ => w z.toNNReal F x y) (dw a F x y) (a : ℝ))
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    let Q := fun z : ℝ => ∫ ω, seedObservable (w z.toNNReal) ψ ω ∂percolationMeasure L z.toNNReal
    ∀ a ∈ Ioo (0 : ℝ) (t : ℝ), HasDerivAt Q (∫ ω, seedRate L ψ w dw a.toNNReal ω ∂percolationMeasure L a.toNNReal) a := by
  intro Q
  let I := Ioo (0 : ℝ) (t : ℝ)
  have hi (x : ℝ) (hx : x ∈ I) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from hx.2).le
  intro a ha
  · let B (f : ℝ≥0 → Config → ℝ) (S : Finset Bond) (x : ℝ) :=
      ∫ ω, f x.toNNReal (Auxiliary1049.mask (Auxiliary1049.active L S) ω) ∂percolationMeasure L x.toNNReal
    refine HasDerivWithinAt.hasDerivAt (s := I) ?_ (Ioo_mem_nhds ha.1 ha.2)
    refine Auxiliary875.derivative_limit (l := atTop) I (convex_Ioo ..) a ha
      (B (fun z => seedObservable (w z) ψ)) (B (seedRate L ψ w dw)) _ _ ?_ ?_ ?_
    · intro S x hx
      have h₀ := Real.toNNReal_pos.mpr (show 0 < x from hx.1)
      have hmark (ω : Config) :
          HasDerivAt (fun x => seedObservable (w x.toNNReal) ψ ω)
            (seedObservable (dw x.toNNReal) ψ ω) (x.toNNReal : ℝ) := by
        by_cases h : (cluster ω 0).Finite
        · obtain ⟨F, hF⟩ := h.exists_finset_coe
          simp only [seedObservable, weighted, ← hF, finLift_coe]
          exact (HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun v _ =>
            (hder _ (hi x hx) h₀ F u v).mul_const _).div_const _
        simp [seedObservable, weighted, finLift, h, hasDerivAt_const]
      have h := Auxiliary1049.finite_derivative hL h₀ (Auxiliary1049.active L S) (fun _ he => (Finset.mem_filter.mp he).2)
        (fun z => seedObservable (w z.toNNReal) ψ) (fun z => seedObservable (dw z.toNNReal) ψ)
        (by simpa only [Real.toNNReal_coe] using hmark)
      rw [Real.coe_toNNReal _ hx.1.le] at h
      exact h.hasDerivWithinAt
    · intro x hx
      exact obsCut (v := fun _ => x.toNNReal) ht (hi x hx) tendsto_const_nhds
        (Eventually.of_forall fun _ => hi x hx) tendsto_id hC hD hw (fun _ _ _ => tendsto_const_nhds) hψ
    · have hv : Tendsto (fun i : Finset Bond × ℝ => i.2.toNNReal) (atTop ×ˢ 𝓝[I] a) (𝓝 a.toNNReal) :=
        (continuous_real_toNNReal.tendsto a).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hvt : ∀ᶠ i : Finset Bond × ℝ in atTop ×ˢ 𝓝[I] a, i.2.toNNReal ≤ t :=
      tendsto_snd.eventually (Filter.Eventually.mono self_mem_nhdsWithin hi)
      exact rateCut hL (Real.toNNReal_pos.mpr ha.1) ht (hi a ha) hv hvt tendsto_fst hC hC' hD hw hdw
        (fun F x y => (hc F x y _ (hi a ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,hvt⟩))
        (fun F x y => (hdc F x y _ (hi a ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,hvt⟩)) hψ

private def dk (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) := (dF L b U {c} {a} (v 2) (v 1)).re
private def dm (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) := sz U * dClock L b U a c + dk L b U a c
private theorem dkDer (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    HasDerivAt (fun x : ℝ => g L x.toNNReal 2 U a c) (dk L β U a c) (β : ℝ) := by
  have h := derivePolynomialF hL hp hb U {c} {a} (volumeTest_bound 2) (volumeTest_bound 1)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h).congr_of_eventuallyEq ?_
  have hnb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  filter_upwards [(ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hnb)] with x hx
  exact (congrArg Complex.re (flip12 hL (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hx) U c a)).symm
private theorem obsAdd (f h : K) (φ : ℕ → ℝ) : obs (f+h) φ = obs f φ + obs h φ := by
  funext ω; simp only [Pi.add_apply,obs,weighted,finLift]; split <;> simp [add_mul,Finset.sum_add_distrib,add_div]
private theorem jumpAdd (hb : (β : ℝ≥0∞) < criticalIntensity L) (f h : K) (φ : ℕ → ℝ) :
    Auxiliary633.jumps (obs (f+h) φ) =ᵐ[percolationMeasure L β] Auxiliary633.jumps (obs f φ) + Auxiliary633.jumps (obs h φ) := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω; obtain ⟨U,hu⟩ := (hω 0).exists_finset_coe
  simp only [Pi.add_apply,Auxiliary633.jumps_eq (le_refl ω) hu.symm,Auxiliary633.jump,← Finset.sum_add_distrib]
  rw [obsAdd]; simp only [Pi.add_apply]
  exact Finset.sum_congr rfl fun e _ => by split <;> ring
private theorem rawTest (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} {C : ℝ} {j : ℕ}
    (hc : 0 ≤ C) (hf : ∀ n, |φ n| ≤ C * (n : ℝ)^j) :
    Integrable φ (clockMuZH L β + clockMuK L β) ∧ Integrable (obs (mass L β) φ) (percolationMeasure L β) ∧
    (∫ n, φ n ∂(clockMuZH L β + clockMuK L β)) = ∫ ω, obs (mass L β) φ ω ∂percolationMeasure L β := by
  obtain ⟨_,⟨i,h⟩,⟨i',h'⟩⟩ := clockTests hL hb le_rfl hc hf
  have hi (k : ℕ+) (d : ℕ) := obsInt hb (mul_nonneg (mp L β 1) (mp L β k)) hc (fun U _ => clockWeight_bound hL hb le_rfl k d U) hf
  have he : mass L β = clockWeight L β 1 1 + clockWeight L β 2 0 := by ext; simp [mass,clockWeight,g]
  rw [he,obsAdd,integral_add_measure i i',integral_add' (hi 1 1) (hi 2 0),h,h']
  exact ⟨i.add_measure i',(hi 1 1).add (hi 2 0),rfl⟩

private theorem partDer (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {φ : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ n, |φ n| ≤ C * (n : ℝ)^0)
    (k : ℕ+) (d : ℕ) (δ : K) (hδ : ∀ U a c, HasDerivAt (fun x : ℝ => g L x.toNNReal k U a c) (δ U a c) (β : ℝ)) :
    let f := clockWeight L β k d
    let df : K := fun U a c => sz U ^ d * δ U a c
    let μ := percolationMeasure L β
    let R := obs df φ + switchingFactor L β • Auxiliary633.jumps (obs f φ)
    Integrable (obs df φ) μ ∧ Integrable R μ ∧ HasDerivAt (fun x : ℝ => ∫ ω, obs (clockWeight L x.toNNReal k d) φ ω ∂percolationMeasure L x.toNNReal)
      (∫ ω, R ω ∂μ) (β : ℝ) := by
  intro f df μ R
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbt' : (β : ℝ) < t := by exact_mod_cast hbt
  have he : β ≤ t := by exact_mod_cast hbt'.le
  obtain ⟨B,W,hB,hW,hw,hd⟩ := deficitRegular hL ht k
  have hWe : W β = δ := by ext U a c;exact (hd β he hp U a c).unique (hδ ..)
  let V (b : ℝ≥0) (U : Block) (a c : Site) := sz U ^ d * W b U a c
  have hV b (h : b ≤ t) U a c : |V b U a c| ≤ B * sz U ^ d := by
    unfold V; rw [abs_mul,abs_of_nonneg (pow_nonneg (sz_nonneg _) _),mul_comm];exact mul_le_mul_of_nonneg_right (hw b h ..) (pow_nonneg (sz_nonneg _) _)
  have H := rateDerivative (w := fun b => clockWeight L b k d) (dw := V) hL ht (mul_nonneg (mp L t 1) (mp L t k)) hB hc
    (fun _ h => clockWeight_bound hL ht h k d) hV (clockWeight_continuous ht k d) (fun U a c => (hW U a c).const_mul _)
    (fun b h h' U a c => (hd b h h' U a c).const_mul _) hf β ⟨NNReal.coe_pos.mpr hp,hbt'⟩
  have hi := obsInt hb hB hc (w := V β) (fun U _ => hV β he U) hf
  have hij : Integrable (Auxiliary1049.jumps (seedObservable f φ)) μ := by
    refine ((integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const (d+0+3)).aemeasurable
      (volumeMoment_lt_top hb _).ne).mul_const (2 * (M L β 1 * M L β k) * C)).mono' (Auxiliary1049.jumps_meas (Auxiliary1049.obs_meas ..)).aestronglyMeasurable ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω; obtain ⟨U,hu⟩ := (hω 0).exists_finset_coe
    simpa [← hu,sz,f] using Auxiliary1049.jumps_bound (le_refl ω) hu.symm (mul_nonneg (mp ..) (mp ..)) hc (clockWeight_bound hL hb le_rfl k d) hf
  simp only [seedRate,Real.toNNReal_coe,V,hWe] at H hi
  exact ⟨hi,hi.add (hij.smul _),H⟩
private theorem volumeDer (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {φ : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ n, |φ n| ≤ C * (n : ℝ)^0) :
    let μ := percolationMeasure L β
    Integrable (obs (dm L β) φ) μ ∧
    HasDerivAt (fun x : ℝ => ∫ n, φ n ∂(clockMuZH L x.toNNReal + clockMuK L x.toNNReal))
      (∫ ω, (obs (dm L β) φ + switchingFactor L β • Auxiliary633.jumps (obs (mass L β) φ)) ω ∂μ) (β : ℝ) := by
  intro μ
  obtain ⟨i,j,h⟩ := partDer hL hp hb hc hf 1 1 _ (deficit_derivative hL hp hb)
  obtain ⟨i',j',h'⟩ := partDer hL hp hb hc hf 2 0 _ (dkDer hL hp hb)
  have he (b) : mass L b = clockWeight L b 1 1 + clockWeight L b 2 0 := by ext; simp [mass,clockWeight,g]
  have hd : dm L β = (fun U a c => sz U ^ 1 * dClock L β U a c) + (fun U a c => sz U ^ 0 * dk L β U a c) := by ext; simp [dm]
  rw [hd,obsAdd,he]
  refine ⟨i.add i',?_⟩
  have hh := h.add h'
  rw [← integral_add' j j'] at hh
  refine (hh.congr_deriv (integral_congr_ae ?_)).congr_of_eventuallyEq ?_
  · filter_upwards [jumpAdd hb (clockWeight L β 1 1) (clockWeight L β 2 0) φ] with ω hω
    simp only [Pi.add_apply,Pi.smul_apply,hω,smul_eq_mul];ring
  have hnb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  filter_upwards [(ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hnb)] with x hx
  obtain ⟨_,⟨i₁,h₁⟩,⟨i₂,h₂⟩⟩ := clockTests hL (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hx) le_rfl hc hf
  exact (integral_add_measure i₁ i₂).trans (congrArg₂ (· + ·) h₁ h₂)

private theorem source1 (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) : src L b U a c = sourceMoment L b U a c 1 := by
  unfold src Auxiliary884.sourceWeight sourceMoment sourceRow; congr 2; funext X;unfold T; refine tsum_congr fun Y => ?_
  simp [Auxiliary884.pairMark,sz]; left; ring
private theorem source2 (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :
    (cyc L b U {a} {c} (v 1) (v 2)).re = sourceMoment L b U a c 2 := by
  unfold cyc sourceMoment sourceRow; congr 2; funext X; simp only [T,← tsum_mul_left]; refine tsum_congr fun Y => ?_
  norm_num [v,volumeTest];ring
private theorem dk_eq (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :
    dk L b U a c = (side L b U c a 2 1).re + (side L b U a c 1 2).re + sourceMoment L b U a c 2 := by
  rw [← source2];simp only [dk,dF,side,Complex.sub_re,Complex.add_re];ring
private def drift (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  3 * gx L b * mass L b U a c + gy L b * g L b 1 U a c + sourceWeight L true b U a c + rem L b U a c + (same L b U a c + ap L b U a c)
private theorem sym_drift (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {U : Block} (hu : U.Nonempty) (a c : Site) :
    dm L β U a c + dm L β U c a = drift L β U a c + drift L β U c a := by
  simp only [dm,dClock_eq hL hb,dk_eq,drift,rem,err2,sourceWeight,ite_true,hu,mass,source1]
  have h1 := sides hL hb U a c; have h2 := sides hL hb U c a
  unfold gx g at h1 h2 ⊢; unfold valK
  linear_combination h1 + h2
private theorem combineV (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (ω : Config)
    (U : Block) (hu : cluster ω 0 = ↑U) :
    obs (dm L β) φ ω = 3 * gx L β * obs (mass L β) φ ω + gy L β * obs (g L β 1) φ ω +
      obs (sourceWeight L true β) φ ω + obs (rem L β) φ ω +
      (∑ b ∈ U, ∑ c ∈ U, (same L β U c b + ap L β U c b) * φ (pivotalDist ω c b)) / (U.card : ℝ) := by
  have hn : U.Nonempty := ⟨0,by rw [← Finset.mem_coe,← hu]; exact mem_cluster_self ..⟩
  have he : obs (dm L β) φ ω = obs (drift L β) φ ω := by
    simp only [obs,weighted,hu,finLift_coe]; congr 1
    have H (f : K) : 2 * (∑ a ∈ U, ∑ c ∈ U, f U a c * φ (pivotalDist ω a c)) =
        ∑ a ∈ U, ∑ c ∈ U, (f U a c + f U c a) * φ (pivotalDist ω a c) := by
      simp only [two_mul,add_mul,Finset.sum_add_distrib];congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by rw [sym_dist]
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0);rw [H,H];simp_rw [sym_drift hL hb hn]
  rw [he,Finset.sum_comm (f := fun b c => (same L β U c b + ap L β U c b) * φ (pivotalDist ω c b))]
  simp only [obs,weighted,hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,drift,
    add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,add_div,mul_div_assoc]

open TreeWitnesses Function Auxiliary631

private theorem offDeficit_translateV (L : ℕ) (β : ℝ≥0) (k : ℕ+) (A : Finset Site) (i j z : Site) :
    offDeficit L β (A.image (· + z)) 1 k (i + z) (j + z) = offDeficit L β A 1 k i j := by
  classical
  unfold offDeficit
  rw [Auxiliary227.offMoment_image, Auxiliary227.offMoment_image]
  congr 2
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
      (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Auxiliary227.clusterOff_shiftConfig,
    (add_left_injective z).encard_image]
  have hf : Function.Injective (fun x : Site => x + z) := add_left_injective z
  exact if_congr (not_congr hf.image_injective.eq_iff) rfl rfl

private theorem clockDeficit_translateV (L : ℕ) (β : ℝ≥0) (k : ℕ+) (A : Finset Site) (b c z : Site) :
    clockDeficit L β (A.image (· + z)) 1 k (b + z) (c + z) = clockDeficit L β A 1 k b c := by
  unfold clockDeficit F18.contactSum
  let e : {x : Site // x ∉ A} ≃ {x : Site // x ∉ A.image (· + z)} :=
    { toFun := fun x => ⟨x.1 + z, fun h => x.2 (by
        obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 h
        exact add_right_cancel hwx ▸ hw)⟩
      invFun := fun x => ⟨x.1 - z, fun h => x.2 (Finset.mem_image.2 ⟨_, h, sub_add_cancel _ _⟩)⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun y => ?_
  show interaction L (x.1 + z - (b + z)) * interaction L (y.1 + z - (c + z)) *
    offDeficit L β (A.image (· + z)) 1 k (x.1 + z) (y.1 + z) = _
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, offDeficit_translateV]
  rfl

private def meanM (L : ℕ) (β : ℝ≥0) (U : Block) (b c : Site) := (mass L β U b c + mass L β U c b) / 2
private def score (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (e : Bond) (U A : Block) (b c : Site) :=
  if p then (if c ∈ A then 0 else w L A (U \ A) * mass L β U b c) else meanM L β U b c * Auxiliary633.gain φ ω e A b c
private def vr (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (e : Bond) (U A : Block) :=
  (∑ b ∈ A, ∑ c ∈ U, score p L β φ ω e U A b c) / (A.card : ℝ)
private def edge (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (x : Site) (e : Bond) :=
  if e ∈ Auxiliary633.bonds ω (blk ω x) then vr p L β φ ω e (blk ω x) (blk (update ω e false) x) else 0
private theorem edgeShift (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (z : Site) (ω : Config) (x : Site) (e : Bond) :
    edge p L β φ (shiftConfig z ω) (x+z) (bondTranslate z e) = edge p L β φ ω x e := by
  have hi := add_left_injective z
  have him (u : Site) (A : Block) : u + z ∈ A.image (· + z) ↔ u ∈ A := by simp
  have hm : bondTranslate z e ∈ Auxiliary633.bonds (shiftConfig z ω) ((blk ω x).image (· + z)) ↔ e ∈ Auxiliary633.bonds ω (blk ω x) := by
    simp only [Auxiliary633.bonds,Finset.mem_filter,shiftConfig_apply_bondTranslate,mem_toBonds,Finset.mem_sym2_iff]; refine and_congr ?_ Iff.rfl
    simp only [show (bondTranslate z e).val = Sym2.map (· + z) e.val from rfl,Sym2.mem_map]
    exact ⟨fun h u hu => (him u _).mp (h _ ⟨u,hu,rfl⟩),by rintro h _ ⟨u,hu,rfl⟩;exact Finset.mem_image_of_mem _ (h u hu)⟩
  unfold edge;rw [blk_shift,update_shift,blk_shift]; refine if_congr hm ?_ rfl; by_cases hf : (cluster ω x).Finite
  · have hA := blk_eq (hf.subset (cluster_mono (Auxiliary633.update_le ω e) x))
    simp only [vr,Finset.sum_image hi.injOn,Finset.card_image_of_injective _ hi]; congr 1
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
    have hd : (↑((blk ω x).image (· + z) \ (blk (update ω e false) x).image (· + z)) : Set Site) = (· + z) '' ((↑(blk ω x) : Set Site) \ ↑(blk (update ω e false) x)) := by rw [Finset.coe_sdiff,Finset.coe_image,Finset.coe_image,Set.image_sdiff hi]
    simp only [score,meanM,mass,g,sz,clockDeficit_translateV,Finset.card_image_of_injective _ hi,w,Finset.coe_image,hd,Auxiliary45.mergeRate_shift,him]
    suffices Auxiliary633.gain φ (shiftConfig z ω) (bondTranslate z e) ((blk (update ω e false) x).image (· + z)) (b+z) (c+z) = Auxiliary633.gain φ ω e (blk (update ω e false) x) b c by rw [this,Finset.coe_sdiff]
    have ha : cluster (update ω e false) b = (blk (update ω e false) x : Set Site) :=
      (cluster_eq_of_mem (show b ∈ cluster (update ω e false) x by rw [← hA];exact hb)).trans hA.symm
    simp only [Auxiliary633.gain,him,Auxiliary678.pivotal_shift,update_shift]; split
    · rfl
    rename_i hn
    have hc' : c ∈ cluster ω b := by
      rw [cluster_eq_of_mem (cluster_mono (Auxiliary633.update_le ω e) x (show b ∈ cluster (update ω e false) x by rw [← hA];exact hb)),← blk_eq hf];exact hc
    by_cases ho : ω e = true
    · obtain ⟨u,v,he,hu,hv⟩ := cut_ends (show e ∈ pivotalBonds ω b c from ⟨ho,hc',by rw [ha]; exact hn⟩)
      rw [ha] at hu hv
      have h' : (bondTranslate z e).val = s(u+z,v+z) := by change Sym2.map (· + z) e.val = _;rw [he];rfl
      rw [near_eq he hu hv,near_eq h' ((him u _).mpr hu) (mt (him v _).mp hv),Auxiliary678.pivotal_shift]
    have hh : update ω e false = ω := update_eq_self_iff.mpr (Bool.eq_false_iff.mpr ho).symm
    exact (hn (show c ∈ (blk (update ω e false) x : Set Site) by rw [← ha,hh];exact hc')).elim
  simp [vr,blk,hf]

private theorem edgeMeas (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (x : Site) (e : Bond) :
    Measurable fun ω => edge p L β φ ω x e := by
  let f (q : Config × Block × Block) := if e ∈ Auxiliary633.bonds q.1 q.2.1 then vr p L β φ q.1 e q.2.1 q.2.2 else 0
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left; rintro ⟨U,A⟩
    have hm : MeasurableSet {ω | e ∈ Auxiliary633.bonds ω U} := by
      simp only [Auxiliary633.bonds,Finset.mem_filter]; exact ms_const_and _ (ms_open e)
    refine Measurable.ite hm ?_ measurable_const; change Measurable (fun ω => vr p L β φ ω e U A); unfold vr
    refine (Finset.measurable_fun_sum A fun b _ => Finset.measurable_fun_sum U fun c _ => ?_).div_const _
    cases p
    · simp only [score,Bool.false_eq_true,ite_false]; apply Measurable.const_mul
      unfold Auxiliary633.gain; by_cases h : c ∈ A
      · simp only [h,↓reduceIte];exact measurable_phi_pivotalDist _ _ _
      · simp only [h,↓reduceIte];exact ((measurable_phi_pivotalDist φ b (Auxiliary633.near A e)).comp (measurable_update_const e false)).const_mul _
    simp only [score,ite_true];exact measurable_const
  exact hf.comp (f := fun ω => (ω,blk ω x,blk (update ω e false) x))
    (measurable_id.prodMk ((blk_meas x).prodMk ((blk_meas x).comp (measurable_update_const e false))))

private def fluxV (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (e : Bond) :=
  edge p L β φ ω 0 e - if e ∈ Auxiliary633.bonds ω (blk ω 0) then (if p then 0 else obs (mass L β) φ (update ω e false)) else 0
private def incV (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) := ∑' e, opened L (fluxV p L β φ) ω e
private theorem meanB (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {U : Block} (hu : U.Nonempty) (a c : Site) :
    |meanM L β U a c| ≤ capV L β * sz U := by
  rw [meanM,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [(abs_add_le ..).trans (add_le_add (mb hL hb hu a c) (mb hL hb hu c a))]
private theorem rowB (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} {D : ℝ}
    (h : ∀ n, |φ n| ≤ D) (p : Bool) (ω : Config) (e : Bond) {U A : Block} (hn : A.Nonempty) (ha : A ⊆ U) :
    ‖vr p L β φ ω e U A‖ ≤ sz U ^ 3 * (capV L β * (2 * D + 1)) := by
  have hu := hn.mono ha; have hx : 1 ≤ sz U := by exact_mod_cast hu.card_pos
  have hd := (abs_nonneg _).trans (h 0); have hc := cv L β; have hp := sz_nonneg U
  have hs (b c) : ‖score p L β φ ω e U A b c‖ ≤ sz U ^ 2 * (capV L β * (2 * D + 1)) := by
    unfold score; split
    · split
      · rw [norm_zero];positivity
      rw [norm_mul]; have hw := (wl hL A (U \ A)).trans (show sz A ≤ sz U by exact_mod_cast Finset.card_le_card ha)
      rw [Complex.norm_real] at hw
      refine (mul_le_mul hw (mb hL hb hu b c) (abs_nonneg _) hp).trans ?_
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (sz U)) hc) hd]
    rw [norm_mul]
    have hg : ‖Auxiliary633.gain φ ω e A b c‖ ≤ 2 * D := by
      unfold Auxiliary633.gain;split
      · exact (h _).trans (by linarith)
      rw [norm_mul];norm_num;exact h _
    exact (mul_le_mul (meanB hL hb hu b c) hg (norm_nonneg _) (by positivity)).trans
      (by calc
        _ ≤ capV L β * sz U ^ 2 * (2 * D + 1) := by gcongr; exact le_self_pow₀ hx (by decide);linarith
        _ = _ := by ring)
  rw [vr,norm_div,Real.norm_of_nonneg (sz_nonneg _),div_le_iff₀ (by exact_mod_cast hn.card_pos)]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun b _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => hs b c)).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,sz];ring

private theorem fluxBound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ}
    (hφ : BddAbove (range fun N => |φ N|)) (p : Bool) :
    Integrable (fun ω => ∑' e, edge p L β φ ω 0 e) (percolationMeasure L β) ∧
    (∫⁻ ω, ∑' e, ‖fluxV p L β φ ω e‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
  obtain ⟨D,hD⟩ := hφ; have hd (n) : |φ n| ≤ D := hD (mem_range_self n)
  have hd' := (abs_nonneg _).trans (hd 0); have hc := cv L β
  let C := capV L β * (2 * D + 1); have hC : 0 ≤ C := by unfold C;positivity
  have hi := (integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const 5).aemeasurable (volumeMoment_lt_top hb 5).ne).mul_const (3*C)
  have he : ∀ᵐ ω ∂percolationMeasure L β, ∑' e, (‖edge p L β φ ω 0 e‖ₑ + ‖fluxV p L β φ ω e‖ₑ) ≤ ‖(((cluster ω 0).encard : ℝ≥0∞)^5).toReal * (3*C)‖ₑ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; let U := blk ω 0; have hu : ↑U = cluster ω 0 := blk_eq (hw 0)
    rw [tsum_eq_sum (s := Auxiliary633.bonds ω U) (fun e he => by simp [fluxV,edge,show e ∉ Auxiliary633.bonds ω (blk ω 0) from he])]
    have hj : (Auxiliary633.bonds ω U).card ≤ U.card ^ 2 := by
      refine (Finset.card_filter_le ..).trans ((Finset.card_le_card_of_injOn Subtype.val
        (fun _ he => mem_toBonds.mp he) Subtype.val_injective.injOn).trans ?_)
      rw [Finset.sym2_eq_image,pow_two,← Finset.card_product];exact Finset.card_image_le
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (sz U^3*(3*C))) ?_).trans ?_
    · intro e he;rw [fluxV];refine (add_le_add le_rfl (eNorm_sub_le ..)).trans ?_
      let A := blk (update ω e false) 0
      have ha : ↑A = cluster (update ω e false) 0 := blk_eq ((hw 0).subset (cluster_mono (Auxiliary633.update_le ω e) 0))
      have hn : A.Nonempty := ⟨0,by rw [← Finset.mem_coe,ha];exact mem_cluster_self ..⟩
      have hs : A ⊆ U := by rw [← Finset.coe_subset,ha,hu];exact cluster_mono (Auxiliary633.update_le ω e) 0
      have hr := rowB hL hb hd p ω e hn hs
      have hv : ‖(if p then (0:ℝ) else obs (mass L β) φ (update ω e false))‖ ≤ sz U ^ 3 * C := by
        split
        · rw [norm_zero]; have := sz_nonneg U;positivity
        rw [obs,weighted,← ha,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,norm_div,Real.norm_of_nonneg (sz_nonneg _),div_le_iff₀ (by exact_mod_cast hn.card_pos)]
        refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun b _ => (norm_sum_le ..).trans (Finset.sum_le_sum (g := fun _ => capV L β * sz A * D) fun c _ => by rw [norm_mul];exact mul_le_mul (mb hL hb hn b c) (hd _) (abs_nonneg _) (mul_nonneg hc (sz_nonneg _)))).trans ?_)
        simp only [Finset.sum_const,nsmul_eq_mul]; have hh : sz A ≤ sz U := by exact_mod_cast Finset.card_le_card hs
        have h1 : 1 ≤ sz U := by exact_mod_cast (hn.mono hs).card_pos
        have h2 : sz A ^ 2 ≤ sz U ^ 3 := (pow_le_pow_left₀ (sz_nonneg _) hh 2).trans (pow_le_pow_right₀ h1 (by decide))
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul h2 (show D ≤ 2*D+1 by linarith) hd' (pow_nonneg (sz_nonneg _) _)) hc) (sz_nonneg A)
        unfold C sz at hm ⊢;linarith only [hm]
      simp only [edge,show e ∈ Auxiliary633.bonds ω (blk ω 0) from he,↓reduceIte,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),← ENNReal.ofReal_add (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal; exact (add_le_add hr (add_le_add hr hv)).trans_eq (by unfold C;ring)
    · rw [Finset.sum_const,nsmul_eq_mul,← hu,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp only [Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,ENNReal.toReal_pow,← ofReal_norm,Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _)); unfold sz
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) (by positivity)).trans_eq (by push_cast;ring)
  have ht := (lintegral_mono_ae he).trans_lt hi.2
  exact ⟨⟨(Measurable.tsum (edgeMeas p L β φ 0)).aestronglyMeasurable,(lintegral_mono fun _ =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun _ => le_self_add)).trans_lt ht⟩,
    ((lintegral_mono fun _ => tsum_le_tsum fun _ => le_add_self).trans_lt ht).ne⟩

end
end Auxiliary1316
end Z6
