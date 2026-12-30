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
import Z6.Assembly.DeficitPositivity
import all Z6.Evolution.FutureFourierMarkTransportAux
import all Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.ExteriorDeficitByRootExposure
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplit
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Assembly.MomentGenerator
import Z6.Assembly.SpatialMassIdentities
import Z6.Evolution.MarkedAttachmentMeans
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
public import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import Z6.Evolution.FutureDistinctSeedMeanMass
import all Z6.Proofs.VolumeMarkedPathSecondDerivative
import all Z6.Proofs.VolumeMarkedPathMarkedDerivative
import Z6.Assembly.AttachmentNormalization

/-! # Uniform deficit path errors -/

@[expose] public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1100
noncomputable section

abbrev Site := Fin 6 → ℤ
abbrev Shape := Finset Site
abbrev Space := EuclideanSpace ℝ (Fin 6)
abbrev Ω := Bond → Bool
abbrev V := ℂ × ℂ × ℂ
abbrev Tuple (n : ℕ) := Fin n → Shape
abbrev Labels := Ω → Shape → Site → Site → Site → Site → ℝ≥0
abbrev Out (U : Shape) := {u : Site // u ∉ U}

variable {L n : ℕ} {β : ℝ≥0}

abbrev gx (L : ℕ) (β : ℝ≥0) := flowG L β * chiReal L β
abbrev R (L : ℕ) (β : ℝ≥0) (U B : Shape) := |(offAttachMoment L β U B 1).toReal - gx L β * B.card|
abbrev S (L : ℕ) (β : ℝ≥0) (U B : Shape) :=
  |(offAttachMoment L β U B 2).toReal - gx L β * zetaReal L β * (1 + vRate L β / 3) * B.card|
abbrev H (L : ℕ) (β : ℝ≥0) (k : Space) (U B : Shape) (v : Site) :=
  ‖(∑' x, (attachWeight L B x : ℂ) * ∑' y, F16.latticePhase (-k) y *
    ((twoPointOff L β (U ∪ B) x y).toReal : ℂ)) - (gx L β : ℂ) *
    markRayleigh L β (Auxiliary580.θ k) * fourierVolume (-k) B‖ * ‖phasedDeletionIncrement L β U B v k‖

theorem gpos (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) : 0 < gx L β :=
  mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos (by simpa using hb))
theorem zpos (hb : (β : ℝ≥0∞) < criticalIntensity L) : 0 < zetaReal L β :=
  zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
private theorem off_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (U B : Shape) (m : ℕ+) :
    ((offAttachMoment L β U B m).toReal : ℂ) = Auxiliary545.T L β (U ∪ B) B (Auxiliary891.powerV m) := by
  have h (x : Site) := Auxiliary47.offMoment_lt_top hb (U ∪ B) m x
  rw [offAttachMoment, ENNReal.tsum_toReal_eq (fun x : {x : Site // x ∉ U ∪ B} =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h x.val).ne), Auxiliary891.mean hb]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..)]
  erw [tsum_subtype_eq_of_support_subset (s := {x | x ∉ U ∪ B})
    (f := fun x => attachWeight L B x * (offMoment L β (U ∪ B) m x).toReal) (fun x hx hx' =>
      hx (by simp [offMoment_of_mem L β hx' m.ne_zero])),
    tsum_eq_sum (s := Auxiliary47.attachCandidates L B) (fun x hx => by
      simp [Auxiliary47.attachWeight_zero_of_notMem L B x hx]), Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
theorem first_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U B : Shape) :
    R L β U B = gx L β * B.card * |contactResidual L β 1 B U| := by
  have h := off_eq hb U B 1
  rw [show Auxiliary891.powerV 1 = _ from Auxiliary891.lin_eq, Auxiliary890.retained hL hb] at h
  have he := Complex.ofReal_injective h
  have hp := gpos hL hb
  change (offAttachMoment L β U B 1).toReal = gx L β * B.card * _ at he
  rw [R, he, mul_add, mul_one, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
theorem second_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U B : Shape) :
    S L β U B = gx L β * zetaReal L β * B.card * |contactResidual L β 2 B U| := by
  have hm := marked_attachment_means_of_inputs (fun _ h _ h' => moment_generator h h')
    cluster_conditioning_indep (fun _ _ h => spatial_mass_identities h) hL hb
  have h := off_eq hb U B 2
  rw [show Auxiliary891.powerV 2 = Auxiliary891.quad from rfl, Auxiliary891.retain2 hL hb hm.2.1] at h
  have he := Complex.ofReal_injective h
  have hp := gpos hL hb
  have hz := zpos hb
  change (offAttachMoment L β U B 2).toReal = gx L β * zetaReal L β * B.card * _ at he
  rw [S, he, mul_add, mul_right_comm (gx L β * zetaReal L β) (B.card : ℝ),
    add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
theorem phase_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (U B : Shape) (v : Site) :
    H L β k U B v = gx L β * ‖Auxiliary580.resid L β k B U * phasedDeletionIncrement L β U B v k‖ := by
  obtain rfl | hn := B.eq_empty_or_nonempty
  · simp [H, attachWeight, fourierVolume, Auxiliary580.resid]
  have hp := gpos hL hb
  have hc : 0 < (B.card : ℝ) := by exact_mod_cast hn.card_pos
  have h0 (X : Shape) (x : Site) := Auxiliary47.offMoment_lt_top hb X 1 x
  have h := Auxiliary543.mean_difference B U (-k) (h0 B) (h0 _)
  dsimp only at h
  rw [Auxiliary543.original_mean B (-k) (mul_pos hp hc), (Auxiliary543.attachment_mean B (B ∪ U) (-k) (h0 _)).2,
    Finset.union_comm B U] at h
  have hv := Auxiliary543.volume_mark (-k) B
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_natCast] at hv
  conv_rhs => rw [norm_mul, ← mul_assoc, ← Complex.norm_of_nonneg hp.le, ← norm_mul]
  rw [H, tsum_eq_sum (s := Auxiliary47.attachCandidates L B) (fun x hx => by
    simp [Auxiliary47.attachWeight_zero_of_notMem L B x hx])]
  simp_rw [fun x => (Auxiliary543.site_mean (h0 (U ∪ B) x) (-k)).2.tsum_eq]
  congr 2
  rw [Auxiliary580.resid, markResidual, ← h, hv]
  rw [Auxiliary580.ray_even hb]
  rw [show Auxiliary543.freq (-k) = Auxiliary580.θ (-k) from rfl]
  simp only [gx, Auxiliary580.gx, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hg := Auxiliary243.flowG_pos hL hb
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hn₁ : (flowG L β : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hn₂ : (chiReal L β : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hnc : (B.card : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp
  ring
abbrev root (L : ℕ) (β : ℝ≥0) (U : Shape) (u : Site) (f : Shape → ℝ≥0∞) := ∫⁻ ω, finLift f (clusterOff U ω u) ∂percolationMeasure L β
abbrev off (L : ℕ) (β : ℝ≥0) (U : Shape) (f : Shape → ℝ≥0∞) :=
  ∫⁻ ω, ∑' B : clustersOff U ω, mergeRate L U B.val * finLift f B.val ∂percolationMeasure L β
theorem root_bound (U : Shape) (u v : Site) (f g : Shape → ℝ≥0∞) (F : Ω → ℂ)
    (h : ∀ ω, ‖(gx L β : ℂ) * F ω‖ₑ ≤ finLift f (clusterOff U ω u) + finLift g (clusterOff U ω v)) :
    ‖(gx L β : ℂ) * (∫ ω, F ω ∂percolationMeasure L β)‖ₑ ≤ root L β U u f + root L β U v g := by
  have hm : Measurable fun ω => finLift f (clusterOff U ω u) :=
    (Auxiliary59.measurable_finLift_ennreal f).comp (Auxiliary47.measurable_clusterOff' U u)
  rw [← integral_const_mul, root, root, ← lintegral_add_left hm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono h)
abbrev change (L : ℕ) (β : ℝ≥0) (take : ℂ → ℂ) (U : Shape) (f : Shape → ℂ)
    (rate : Set Site → ℝ) := ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
    finLift (fun B => take (f (U ∪ B) - f U)) Y ∂percolationMeasure L β
theorem change_bound (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖)
    (U A : Shape) (f : Shape → ℂ) (g : Shape → ℝ) (w : Set Site → ℝ)
    (hw : ∀ B : Shape, w B = (mergeRate L A B).toReal * g B) :
    ‖change L β take U f w‖ₑ ≤ ∫⁻ ω, ∑' Y : clustersOff U ω, mergeRate L A Y.val *
        finLift (fun B => ENNReal.ofReal (|g B| * ‖f U - f (U ∪ B)‖)) Y ∂percolationMeasure L β := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun Y => ?_))
  generalize Y.val = D
  by_cases hd : D.Finite
  · obtain ⟨B,rfl⟩ := hd.exists_finset_coe
    rw [finLift_coe, finLift_coe, ← ofReal_norm, norm_mul, ht, norm_sub_rev, Complex.norm_real,
      Real.norm_eq_abs, hw, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul_left ENNReal.ofReal_toReal_le _
  · simp [finLift, hd]
theorem basic_change (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) (U : Shape) (f : Shape → ℂ) :
    ‖change L β take U f (fun Y => (mergeRate L U Y).toReal)‖ₑ ≤
      off L β U (fun B => ENNReal.ofReal ‖f U - f (U ∪ B)‖) := by
  simpa only [abs_one, one_mul] using change_bound (L := L) (β := β) take ht U U f (fun _ => 1)
      (fun Y => (mergeRate L U Y).toReal) (fun B => (mul_one _).symm)
theorem ink_pos (hb : (β : ℝ≥0∞) < criticalIntensity L) (U B : Shape) (m : ℕ+) (v : Site) :
    0 ≤ momentDeletionIncrement L β U B m v :=
  sub_nonneg.mpr (ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hb U m v).ne
    (Auxiliary558.offMoment_union_le ..))
theorem lift_bound (f : Shape → ℂ) (g : Shape → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (h : ∀ B, w * ‖f B‖ = g B) (D : Set Site) (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) :
    ‖(w : ℂ) * take (finLift f D)‖ₑ ≤ finLift (fun B => ENNReal.ofReal (g B)) D := by
  rw [← ofReal_norm, norm_mul, ht, Complex.norm_of_nonneg hw]
  unfold finLift
  split <;> simp [h]
abbrev d (L : ℕ) (β : ℝ≥0) (k : Space) (U : Shape) (u v : Site) := ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
abbrev q (L : ℕ) (β : ℝ≥0) (m : ℕ+) (U : Shape) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
abbrev rH (L : ℕ) (β : ℝ≥0) (k : Space) (U : Shape) (u v : Site) (ω : Ω) :=
  finLift (fun B => Auxiliary580.resid L β k B U * phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
abbrev r (L : ℕ) (β : ℝ≥0) (p m : ℕ+) (U : Shape) (u v : Site) (ω : Ω) :=
  finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
    momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
abbrev r₂ (L : ℕ) (β : ℝ≥0) (U : Shape) (u v : Site) (ω : Ω) :=
  finLift (fun B => ((zetaReal L β * B.card * contactResidual L β 2 B U *
    momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
abbrev rr (L : ℕ) (β : ℝ≥0) (m : ℕ+) (U : Shape) (v : Site) (B : Shape) :=
  ENNReal.ofReal (R L β U B * momentDeletionIncrement L β U B m v)
abbrev ss (L : ℕ) (β : ℝ≥0) (U : Shape) (v : Site) (B : Shape) :=
  ENNReal.ofReal ((2 * B.card * R L β U B + S L β U B) * momentDeletionIncrement L β U B 1 v)
theorem r_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) (m : ℕ+) (U : Shape) (u v : Site) (ω : Ω) :
    ‖(gx L β : ℂ) * take (r L β 1 m U u v ω)‖ₑ ≤ finLift (rr L β m U v) (clusterOff U ω u) := by
  refine lift_bound _ (fun B => R L β U B * momentDeletionIncrement L β U B m v)
    _ (gpos hL hb).le (fun B => ?_) _ _ ht
  rw [first_eq hL hb, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (ink_pos hb ..), abs_of_nonneg (by positivity)]
  simp only [show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one, mul_assoc]
theorem s_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) (U : Shape) (u v : Site) (ω : Ω) :
    ‖(gx L β : ℂ) * (2 * take (r L β 2 1 U u v ω) + take (r₂ L β U u v ω))‖ₑ ≤
    finLift (ss L β U v) (clusterOff U ω u) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_of_nonneg (gpos hL hb).le]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le ..)
    (gpos hL hb).le)).trans ?_
  rw [norm_mul, ht, ht]
  unfold r r₂ finLift
  split
  · simp only [ss, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast,
      abs_of_nonneg (ink_pos hb ..), abs_of_nonneg (zpos hb).le, first_eq hL hb, second_eq hL hb,
      Complex.norm_ofNat, show ((2 : ℕ+) : ℕ) = 2 from rfl]
    apply le_of_eq
    congr 1
    ring
  · simp
abbrev chords (L : ℕ) (A : Tuple n) := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), mergeRate L (A i) (A j)
abbrev cut (L : ℕ) (A : Tuple n) (c : Bool) := if c then ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal else 0
theorem cut_bound (L : ℕ) (A : Tuple n) (c : Bool) : ‖(cut L A c : ℂ)‖ₑ ≤ chords L A := by
  cases c
  · simp [cut]
  simp only [cut, ite_true, Complex.ofReal_sum]
  exact (eNorm_sum_le ..).trans (Finset.sum_le_sum fun _ _ =>
    (eNorm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => Auxiliary580.ecast_le _))
theorem combine (L : ℕ) (β : ℝ≥0) (A : Tuple n) (c : Bool) (take : ℂ → ℂ)
    (ht : ∀ z, ‖take z‖ = ‖z‖) (U : Shape) (f : Shape → ℂ)
    {a : ℂ} {x : ℝ≥0∞} (ha : ‖a‖ₑ ≤ x) :
    ‖a + change L β take U f (fun Y => (mergeRate L U Y).toReal) - (cut L A c : ℂ) * f U‖ₑ ≤
      x + chords L A * ENNReal.ofReal ‖f U‖ + off L β U (fun B => ENNReal.ofReal ‖f U - f (U ∪ B)‖) := by
  rw [ofReal_norm, ← sub_add_eq_add_sub]
  refine (eNorm_add_le ..).trans (add_le_add (eNorm_sub_le.trans (add_le_add ha ?_))
    (basic_change take ht U f))
  rw [eNorm_mul]
  exact mul_le_mul_left (cut_bound ..) _
abbrev cost (L : ℕ) (β : ℝ≥0) (A : Tuple n) (x : ℝ≥0∞) (f : Shape → ℝ) :=
  let U := pathUnion A
  x + chords L A * ENNReal.ofReal (f U) + off L β U (fun B => ENNReal.ofReal |f U - f (U ∪ B)|)
abbrev hcost (L : ℕ) (β : ℝ≥0) (k : Space) (A : Tuple n) (u v : Site) :=
  let U := pathUnion A
  root L β U u (fun B => ENNReal.ofReal (H L β k U B v)) +
    root L β U v (fun B => ENNReal.ofReal (H L β (-k) U B u)) + chords L A * ENNReal.ofReal ‖d L β k U u v‖ +
    off L β U (fun B => ENNReal.ofReal ‖d L β k U u v - d L β k (U ∪ B) u v‖)
abbrev acost (L : ℕ) (β : ℝ≥0) (i : Fin n) (A : Tuple n) (u v : Site) :=
  let U := pathUnion A
  let f D := offDeficit L β D 1 1 u v
  ((A i).card : ℝ≥0∞) * cost L β A
    (root L β U u (rr L β 1 U v) + root L β U v (rr L β 1 U u)) f +
    ENNReal.ofReal (R L β (otherClustersUnion A i) (A i) * f U) +
    (∫⁻ ω, ∑' B : clustersOff U ω, mergeRate L (A i) B.val * finLift (fun D =>
      ENNReal.ofReal ((D.card : ℝ) * |f U - f (U ∪ D)|)) B.val ∂percolationMeasure L β)
abbrev kcost (L : ℕ) (β : ℝ≥0) (A : Tuple n) (u v : Site) :=
  let U := pathUnion A
  cost L β A (root L β U u (rr L β 2 U v) + root L β U v (ss L β U u))
    (fun D => offDeficit L β D 1 2 u v)
abbrev rule (L : ℕ) (β : ℝ≥0) (i : Fin n) (k : Space) (take : ℂ → ℂ)
    (c : Bool) (A : Tuple n) (u v : Site) : V :=
  let U := pathUnion A
  let a := (A i).card
  let W (Y : Set Site) := (mergeRate L U Y).toReal
  let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
  let μ := percolationMeasure L β
  let first := (gx L β : ℂ) * (∫ η, take (rH L β k U u v η) + take (rH L β (-k) U v u η) ∂μ) +
    change L β take U (fun D => d L β k D u v) W - (cut L A c : ℂ) * d L β k U u v
  let marked := (a : ℂ) * ((gx L β : ℂ) * (∫ η, take (r L β 1 1 U u v η) + take (r L β 1 1 U v u η) ∂μ) +
    change L β take U (fun D => q L β 1 D u v) W - (cut L A c : ℂ) * q L β 1 U u v) +
    (gx L β * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) *
      q L β 1 U u v) + change L β take U (fun D => q L β 1 D u v) Wmk
  let second := (gx L β : ℂ) * (∫ η, take (r L β 1 2 U u v η) + 2 * take (r L β 2 1 U v u η) +
    take (r₂ L β U v u η) ∂μ) + change L β take U (fun D => q L β 2 D u v) W -
    (cut L A c : ℂ) * q L β 2 U u v
  (first, marked, second)
theorem h_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) (k : Space) (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) (c : Bool) (A : Tuple n) (u v : Site) :
    ‖(rule L β i k take c A u v).1‖ₑ ≤ hcost L β k A u v := by
  apply combine L β A c take ht (pathUnion A) (fun D => d L β k D u v)
  apply root_bound
  intro ω
  rw [mul_add]
  exact (eNorm_add_le ..).trans (add_le_add
    (lift_bound _ _ _ (gpos hL hb).le (fun B => (phase_eq hL hb k _ B v).symm) _ take ht)
    (lift_bound _ _ _ (gpos hL hb).le (fun B => (phase_eq hL hb (-k) _ B u).symm) _ take ht))
theorem q_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Tuple n) (c : Bool) (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖)
    (m : ℕ+) (u v : Site) {a : ℂ} {x : ℝ≥0∞} (ha : ‖a‖ₑ ≤ x) :
    let U := pathUnion A
    ‖a + change L β take U (fun D => q L β m D u v) (fun Y => (mergeRate L U Y).toReal) -
      (cut L A c : ℂ) * q L β m U u v‖ₑ ≤ cost L β A x (fun D => offDeficit L β D 1 m u v) := by
  have hp := (deficit_positivity hL hb).1 (pathUnion A) 1 m le_rfl m.pos u v
  simpa only [q, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    using combine L β A c take ht (pathUnion A) (fun D => q L β m D u v) ha
theorem k_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) (k : Space) (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) (c : Bool) (A : Tuple n) (u v : Site) :
    ‖(rule L β i k take c A u v).2.2‖ₑ ≤ kcost L β A u v := by
  apply q_bound hL hb A c take ht 2 u v
  apply root_bound
  intro ω
  rw [add_assoc, mul_add]
  exact (eNorm_add_le ..).trans (add_le_add (r_bound hL hb take ht 2 _ u v ω)
    (s_bound hL hb take ht _ v u ω))
theorem a_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) (k : Space) (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) (c : Bool) (A : Tuple n) (u v : Site) :
    ‖(rule L β i k take c A u v).2.1‖ₑ ≤ acost L β i A u v := by
  dsimp only [rule, acost]
  refine (eNorm_add_le ..).trans (add_le_add ((eNorm_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [eNorm_mul, ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    apply mul_le_mul_right
    apply q_bound hL hb A c take ht 1 u v
    apply root_bound
    intro ω
    rw [mul_add]
    exact (eNorm_add_le ..).trans (add_le_add (r_bound hL hb take ht 1 _ u v ω)
      (r_bound hL hb take ht 1 _ v u ω))
  · have hp := (deficit_positivity hL hb).1 (pathUnion A) 1 1 le_rfl le_rfl u v
    have hg := gpos hL hb
    rw [← ofReal_norm, norm_mul, Complex.norm_of_nonneg (by positivity), ht, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, q, show ((1 : ℕ+) : ℕ) = 1 from rfl,
      Complex.norm_of_nonneg hp, first_eq hL hb, ← mul_assoc]
  · simpa only [q, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Nat.abs_cast,
      show ((1 : ℕ+) : ℕ) = 1 from rfl]
      using change_bound (L := L) (β := β) take ht (pathUnion A) (A i)
        (fun D => q L β 1 D u v) (fun B => (B.card : ℝ))
        (fun Y => (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal) (by simp)
variable [NeZero n]
abbrev internal (U : Shape) (ω : Ω) : Ω := fun e =>
  if ∀ x ∈ e.val, x ∈ U then ω e else false
abbrev kern (L : ℕ) (w : Labels) (F : Tuple n → Site → Site → V) (ω : Ω) (A : Tuple n) :=
  let U := pathUnion A
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ∑' u : Out U, ∑' v : Out U,
    (interaction L (u.val - b) * interaction L (v.val - c) * (w (internal U ω) U b c u v : ℝ)) •
      F A u v
abbrev arg (n : ℕ) [NeZero n] (ω : Ω) :=
  {A : Tuple n // (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)}
abbrev terms (L : ℕ) (K : Ω → Tuple n → V) (ω : Ω) (A : arg n ω) := (pathWeight L A.val).toReal • K ω A.val
abbrev inv (ω : Ω) := (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹
abbrev obs (L : ℕ) (K : Ω → Tuple n → V) (ω : Ω) := inv ω • ∑' A, terms L K ω A
abbrev row (L : ℕ) (f : Tuple n → Site → Site → ℝ≥0∞) (A : Tuple n) :=
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ((1 : ℝ≥0) : ℝ≥0∞) * ∑' u : Out (pathUnion A), ∑' v : Out (pathUnion A),
    ENNReal.ofReal (interaction L (u.val - b) * interaction L (v.val - c)) * f A u v
abbrev path (L : ℕ) (β : ℝ≥0) (f : Tuple n → Site → Site → ℝ≥0∞) := rootBracket L β fun ω => finLift fun D =>
    ∑' A : {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω D}, pathWeight L A.val * row L f A.val
omit [NeZero n] in
theorem ptSum {ι : Type} (p : V →L[ℝ] ℂ) (f : ι → V) : ‖p (∑' i, f i)‖ₑ ≤ ∑' i, ‖p (f i)‖ₑ := by
  by_cases h : Summable f
  · rw [p.map_tsum h]; exact eNorm_tsum_le_tsum_eNorm
  · simp [tsum_eq_zero_of_not_summable h]
theorem ker_bound (p : V →L[ℝ] ℂ) {F : Tuple n → Site → Site → V}
    {f : Tuple n → Site → Site → ℝ≥0∞} (h : ∀ A u v, ‖p (F A u v)‖ₑ ≤ f A u v)
    {w : Labels} (hw : ∀ ω U b c u v, w ω U b c u v ≤ 1) (ω : Ω) (A : Tuple n) :
    ‖p (kern L w F ω A)‖ₑ ≤ row L f A := by
  simp only [kern, map_sum, row, ENNReal.coe_one, one_mul]
  refine (eNorm_sum_le ..).trans (Finset.sum_le_sum fun b _ =>
    (eNorm_sum_le ..).trans (Finset.sum_le_sum fun c _ =>
      (ptSum p _).trans (tsum_le_tsum fun u =>
        (ptSum p _).trans (tsum_le_tsum fun v => ?_))))
  rw [map_smul, eNorm_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg (Bridge.interaction_nonneg ..) (Bridge.interaction_nonneg ..))
      (NNReal.coe_nonneg _))]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
    (mul_nonneg (Bridge.interaction_nonneg ..) (Bridge.interaction_nonneg ..))
    (by exact_mod_cast hw ..))) (h ..)
theorem meas_kern {w : Labels} (hm : ∀ U b c u v, Measurable fun ω => w ω U b c u v)
    (L : ℕ) (F : Tuple n → Site → Site → V) (A : Tuple n) : Measurable fun ω => kern L w F ω A := by
  have hi (U : Shape) : Measurable (internal U) := by
    apply Measurable.of_eval
    intro e
    unfold internal
    split_ifs
    · exact measurable_pi_apply e
    · exact measurable_const
  exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    Measurable.tsum fun _ => Measurable.tsum fun _ =>
      (measurable_const.mul (((hm _ _ _ _ _).comp (hi _)).coe_nnreal_real)).smul measurable_const
theorem meas_sum {E : Type} [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace E]
    [MeasurableAdd₂ E]
    (F : Ω → Tuple n → E) (hm : ∀ A, Measurable fun ω => F ω A) :
    Measurable fun ω => ∑' A : arg n ω, F ω A.val := by
  have he (ω : Ω) : ∑' A : arg n ω, F ω A.val =
      ∑' A : Tuple n, (Auxiliary580.valid A).indicator (fun η => F η A) ω := by
    rw [show (∑' A, (Auxiliary580.valid A).indicator (fun η => F η A) ω) =
      ∑' A, {A : Tuple n | ω ∈ Auxiliary580.valid A}.indicator (F ω) A from
        tsum_congr (fun A => by simp [indicator]), ← tsum_subtype]
    rfl
  simp_rw [he]
  exact Measurable.tsum fun A => (hm A).indicator (Auxiliary580.valid_meas A)
abbrev total (L : ℕ) (f : Tuple n → Site → Site → ℝ≥0∞) (ω : Ω) :=
  ∑' A : arg n ω, pathWeight L A.val * row L f A.val
abbrev vol (ω : Ω) := ((cluster ω 0).encard : ℝ≥0∞)
theorem path_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Tuple n → Site → Site → ℝ≥0∞) :
    path L β f = ∫⁻ ω, total L f ω / vol ω ∂percolationMeasure L β := by
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  have hf : (cluster ω 0).Finite := Set.encard_lt_top_iff.mp
    (ENat.toENNReal_lt_top.mp hω.lt_top)
  obtain ⟨D, hD⟩ := hf.exists_finset_coe
  dsimp only [total, arg, vol]
  rw [← hD, finLift_coe]
theorem project (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {w : Labels} (hw : ∀ ω U b c u v, w ω U b c u v ≤ 1)
    (hm : ∀ U b c u v, Measurable fun ω => w ω U b c u v)
    (p : V →L[ℝ] ℂ) {F : Tuple n → Site → Site → V} {f : Tuple n → Site → Site → ℝ≥0∞}
    (h : ∀ A u v, ‖p (F A u v)‖ₑ ≤ f A u v) (hf : path L β f ≠ ⊤) :
    let K := kern L w F
    let μ := percolationMeasure L β
    (∀ᵐ ω ∂μ, Summable fun A => p (terms L K ω A)) ∧
      Integrable (fun ω => p (obs L K ω)) μ ∧ ‖∫ ω, p (obs L K ω) ∂μ‖ₑ ≤ path L β f := by
  intro K μ
  have hs (ω : Ω) : (∑' A, ‖p (terms L K ω A)‖ₑ) ≤ total L f ω := by
    refine tsum_le_tsum fun A => ?_
    rw [terms, map_smul, eNorm_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul' ENNReal.ofReal_toReal_le (ker_bound p h hw ω _)
  have hm' : Measurable fun ω => total L f ω / vol ω :=
    (meas_sum (fun _ A => pathWeight L A * row L f A) (fun _ => measurable_const)).div
      measurable_encard_cluster
  rw [path_eq hb] at hf ⊢
  have hi : (∫⁻ ω, ‖p (obs L K ω)‖ₑ ∂μ) ≤ ∫⁻ ω, total L f ω / vol ω ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_encard_cluster_ne_top hb] with ω ht
    have h0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    rw [obs, inv, map_smul, eNorm_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht),
      ENNReal.ofReal_toReal ht, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_left ((ptSum p _).trans (hs ω)) _
  refine ⟨?_, ⟨?_, hi.trans_lt hf.lt_top⟩, (eNorm_integral_le_lintegral_eNorm _).trans hi⟩
  · filter_upwards [ae_lt_top hm' hf, ae_encard_cluster_ne_top hb] with ω hω ht
    have hu : total L f ω ≠ ⊤ := by
      have hd := ENNReal.mul_ne_top hω.ne ht
      rwa [ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' ht] at hd
    exact Summable.of_eNorm ((hs ω).trans_lt hu.lt_top).ne
  · have hmK : Measurable fun ω => ∑' A, terms L K ω A := meas_sum (fun ω A => (pathWeight L A).toReal • K ω A)
        (fun A => (meas_kern hm L F A).const_smul (pathWeight L A).toReal)
    exact (p.continuous.measurable.comp
      (measurable_encard_cluster.ennreal_toReal.inv.smul hmK)).aestronglyMeasurable
abbrev estimate (L : ℕ) (β : ℝ≥0) (b : ℝ) (K : Ω → Tuple n → V) :=
  let μ := percolationMeasure L β
  let a := gx L β * cycleUnitU L β (n+1)
  let t := a * zetaReal L β
  (∀ᵐ ω ∂μ, Summable (terms L K ω)) ∧ Integrable (obs L K) μ ∧
    let e := ∫ ω, obs L K ω ∂μ
    ‖e.1‖ / a + ‖e.2.1‖ / t + ‖e.2.2‖ / t ≤ b
abbrev major (L : ℕ) (β : ℝ≥0) (i : Fin n) (k : Space) (b : ℝ) :=
  let a := gx L β * cycleUnitU L β (n+1)
  let t := a * zetaReal L β
  path L β (n := n) (hcost L β k) / ENNReal.ofReal a + path L β (acost L β i) / ENNReal.ofReal t +
    path L β (n := n) (kcost L β) / ENNReal.ofReal t ≤ ENNReal.ofReal b
theorem div_fin {x : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (h : x / ENNReal.ofReal a < ⊤) : x ≠ ⊤ := by
  have hd := ENNReal.mul_ne_top h.ne (ENNReal.ofReal_ne_top (r := a))
  rwa [ENNReal.div_mul_cancel (by simpa using ha) ENNReal.ofReal_ne_top] at hd
abbrev fst : V →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ _ _
abbrev mid : V →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ _ _)
abbrev lst : V →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ _ _)
theorem bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hu : 0 < cycleUnitU L β (n+1)) (i : Fin n) (k : Space) {b : ℝ} (hb0 : 0 ≤ b)
    (hmj : major L β i k b) (take : ℂ → ℂ) (ht : ∀ z, ‖take z‖ = ‖z‖) (c : Bool)
    {w : Labels} (hw : ∀ ω U b c u v, w ω U b c u v ≤ 1)
    (hm : ∀ U b c u v, Measurable fun ω => w ω U b c u v) :
    estimate L β b (kern L w (rule L β i k take c)) := by
  have ha := mul_pos (gpos hL hb) hu
  have ht' := mul_pos ha (zpos hb)
  dsimp only [major] at hmj
  obtain ⟨h₁₂,h₃⟩ := ENNReal.add_lt_top.mp (hmj.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp h₁₂
  let F := rule L β i k take c
  obtain ⟨hs₁,hi₁,he₁⟩ := project hb hw hm fst (F := F)
    (h_bound hL hb i k take ht c) (div_fin ha h₁)
  obtain ⟨hs₂,hi₂,he₂⟩ := project hb hw hm mid (F := F)
    (a_bound hL hb i k take ht c) (div_fin ht' h₂)
  obtain ⟨hs₃,hi₃,he₃⟩ := project hb hw hm lst (F := F)
    (k_bound hL hb i k take ht c) (div_fin ht' h₃)
  have hi : Integrable (obs L (kern L w F)) (percolationMeasure L β) := hi₁.prodMk (hi₂.prodMk hi₃)
  refine ⟨?_, hi, ?_⟩
  · filter_upwards [hs₁,hs₂,hs₃] with ω s t u
    exact (s.hasSum.prodMk (t.hasSum.prodMk u.hasSum)).summable
  · rw [fst.integral_comp_comm hi] at he₁
    rw [mid.integral_comp_comm hi] at he₂
    rw [lst.integral_comp_comm hi] at he₃
    apply (ENNReal.ofReal_le_ofReal_iff hb0).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_div_of_pos ht',
      ENNReal.ofReal_div_of_pos ht', ofReal_norm, ofReal_norm, ofReal_norm]
    exact (add_le_add (add_le_add (ENNReal.div_le_div_right he₁ _)
      (ENNReal.div_le_div_right he₂ _)) (ENNReal.div_le_div_right he₃ _)).trans hmj
abbrev atRank (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (b : ℝ) :=
  let nt : ℂ → ℂ := fun z => (‖z‖ : ℂ)
  let check := fun (k : Space) (i : Fin n) take c w =>
    estimate L β b (kern L w (rule L β i k take c))
  0 < cycleUnitU L β (n+1) ∧ ∀ (k : Space) (i : Fin n), ‖k‖ * corrLength L β ≤ 1 →
    check k i id true (fun _ _ _ _ _ _ => 1) ∧ check k i nt false (fun _ _ _ _ _ _ => 1) ∧
    (n = 1 → ∀ w : Labels, (∀ U b c u v, Measurable fun ω => w ω U b c u v) →
      (∀ ω U b c u v, w ω U b c u v ≤ 1) → check k i id false w ∧ check k i nt false w)
theorem rank_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) {b : ℝ} (hb0 : 0 ≤ b)
    (h : ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 → ∀ i : Fin n, major L β i k b) : atRank L β n b := by
  have hu : 0 < cycleUnitU L β (n+1) :=
    mul_pos (mul_pos (chiReal_pos (by simpa using hb)) (pow_pos (gpos hL hb) _)) hl
  refine ⟨hu, fun k i hk => ?_⟩
  have ht (z : ℂ) : ‖(‖z‖ : ℂ)‖ = ‖z‖ := Complex.norm_of_nonneg (norm_nonneg z)
  have hb' := bound hL hb hu i k hb0 (h k hk i)
  exact ⟨hb' id (fun _ => rfl) true (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => measurable_const),
    hb' _ ht false (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => measurable_const),
    fun _ _ hm hw => ⟨hb' id (fun _ => rfl) false hw hm, hb' _ ht false hw hm⟩⟩
theorem major_mono {i : Fin n} {k : Space} {a b : ℝ}
    (h : major L β i k a) (hab : a ≤ b) : major L β i k b := h.trans (ENNReal.ofReal_le_ofReal hab)
theorem min_pos {N : ℕ} (f : Fin (N+1) → ℝ) (h : ∀ i, 0 < f i) : ∃ c > (0 : ℝ), ∀ i, c ≤ f i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨_,h i,fun j => hi j (Finset.mem_univ _)⟩
theorem max_pos {N : ℕ} (f : Fin (N+1) → ℝ) (h : ∀ i, 0 < f i) : ∃ c > (0 : ℝ), ∀ i, f i ≤ c := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨_,h i,fun j => hi j (Finset.mem_univ _)⟩
abbrev Test := Site → Site → ℝ≥0∞
abbrev ct (L : ℕ) (F : Shape) (b c : Site) (f : Test) :=
  ∑' x : Out F, ∑' y : Out F, ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) * f x y
variable (F : Shape) (b c : Site)
theorem ct_add (f g : Test) : ct L F b c (fun x y => f x y + g x y) = ct L F b c f + ct L F b c g := by
  simp only [ct, mul_add, tsum_add]
theorem ct_mul (a : ℝ≥0∞) (f : Test) : ct L F b c (fun x y => a * f x y) = a * ct L F b c f := by
  simp only [ct, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _
theorem ct_le (f : Site → Site → ℝ) (g : Test) (h : ∀ x y, ‖f x y‖ₑ ≤ g x y) :
    ‖F18.contactSum L F b c f‖ₑ ≤ ct L F b c g := by
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun x =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun y => ?_))
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg
    (mul_nonneg (Bridge.interaction_nonneg ..) (Bridge.interaction_nonneg ..))]
  exact mul_le_mul_right (h ..) _
theorem clock_eq (B : Shape) (m : ℕ+) :
    clockDeficit L β (F ∪ B) 1 m b c = F18.contactSum L F b c (offDeficit L β (F ∪ B) 1 m) := by
  let g (x y : Site) := interaction L (x - b) * interaction L (y - c) * offDeficit L β (F ∪ B) 1 m x y
  have h (x y : Site) (h : x ∈ F ∪ B ∨ y ∈ F ∪ B) : g x y = 0 := by
    dsimp only [g]
    rw [Auxiliary555.offDeficit_eq_zero one_ne_zero m.ne_zero h, mul_zero]
  have he (U : Shape) (hu : U ⊆ F ∪ B) : (∑' x : Out U, ∑' y : Out U, g x y) = ∑' x, ∑' y, g x y := by
    have hy (x : Site) : (∑' y : Out U, g x y) = ∑' y, g x y :=
      tsum_subtype_eq_of_support_subset (s := {y | y ∉ U}) (f := g x)
        (fun y hy h' => hy (h x y (Or.inr (hu h'))))
    simp_rw [hy]
    exact tsum_subtype_eq_of_support_subset (s := {x | x ∉ U}) (f := fun x => ∑' y, g x y)
      (fun x hx h' => hx (by simp [fun y => h x y (Or.inl (hu h'))]))
  exact (he _ (Finset.Subset.refl _)).trans (he _ Finset.subset_union_left).symm
abbrev diff (L : ℕ) (β : ℝ≥0) (F B : Shape) (m : ℕ+) (x y : Site) :=
  ENNReal.ofReal |offDeficit L β F 1 m x y - offDeficit L β (F ∪ B) 1 m x y|
theorem change_le (B : Shape) (m : ℕ+) : ‖F18.deficitChange L β F B m b c‖ₑ ≤ ct L F b c (diff L β F B m) := by
  rw [F18.deficitChange, clock_eq, Real.eNorm_eq_ofReal_abs, abs_abs, ← Real.eNorm_eq_ofReal_abs]
  let f := offDeficit L β F 1 m
  let g := offDeficit L β (F ∪ B) 1 m
  have he := Auxiliary701.contactSum_add L F b c (fun x y => f x y - g x y) g f
    (by intros; exact (sub_add_cancel ..).symm)
  rw [clockDeficit, show ((1 : ℕ+) : ℕ) = 1 from rfl, he, add_sub_cancel_right]
  exact ct_le F b c _ _ fun _ _ => (Real.eNorm_eq_ofReal_abs _).le
theorem off_meas (L : ℕ) (g : Shape → ℝ≥0∞) :
    Measurable fun ω => ∑' B : clustersOff F ω, mergeRate L F B.val * finLift g B.val :=
  Auxiliary45.measurable_tsum_clustersOff F (fun B => mergeRate L F B * finLift g B) (by intro B h; simp [finLift, h])
theorem merger_le (f : Shape → ℝ) (g : Shape → Test)
    (h : ∀ B, ‖f B‖ₑ ≤ ct L F b c (g B)) :
    ‖F18.mergerError L β F f‖ₑ ≤ ct L F b c (fun x y => off L β F (fun B => g B x y)) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  let G (x y : Site) (ω : Ω) := ∑' B : clustersOff F ω, mergeRate L F B * finLift (fun S => g S x y) B
  let J (x y : Out F) := ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c))
  have hm (x y : Out F) : Measurable fun ω => J x y * G x y ω := measurable_const.mul (off_meas F L _)
  have he : ct L F b c (fun x y => off L β F (fun B => g B x y)) =
      ∫⁻ ω, ∑' x : Out F, ∑' y : Out F, J x y * G x y ω ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun x => (Measurable.tsum (hm x)).aemeasurable)]
    refine tsum_congr fun x => ?_
    rw [lintegral_tsum (fun y => (hm x y).aemeasurable)]
    exact tsum_congr fun y => (lintegral_const_mul _ (off_meas F L _)).symm
  rw [he]
  refine lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm.trans ?_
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
    refine (mul_le_mul' ENNReal.ofReal_toReal_le (h B)).trans_eq ?_
    simp only [ct, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _
  · simp [finLift,hd]
abbrev left (L : ℕ) (β : ℝ≥0) (F : Shape) (m : ℕ+) (B : Shape) (v : Site) := clockSigmaOne L β F B * momentDeletionIncrement L β F B m v
abbrev right (L : ℕ) (β : ℝ≥0) (F B : Shape) (v : Site) :=
  (2 * B.card * clockSigmaOne L β F B + clockSigmaTwo L β F B) * momentDeletionIncrement L β F B 1 v
abbrev roots (L : ℕ) (β : ℝ≥0) (F : Shape) (f g : Shape → Site → ℝ) (x y : Site) :=
  root L β F x (fun B => ‖f B y‖ₑ) + root L β F y (fun B => ‖g B x‖ₑ)
abbrev seedH (L : ℕ) (β : ℝ≥0) (F : Shape) (x y : Site) :=
  roots L β F (left L β F 1) (left L β F 1) x y + off L β F (fun B => diff L β F B 1 x y)
abbrev seedM (L : ℕ) (β : ℝ≥0) (F : Shape) (x y : Site) :=
  F.card * seedH L β F x y + (ENNReal.ofReal (R L β ∅ F * offDeficit L β F 1 1 x y) +
    off L β F (fun B => B.card * diff L β F B 1 x y + diff L β F B 2 x y) +
    roots L β F (left L β F 2) (right L β F) x y)
theorem roots_le (f g : Shape → Site → ℝ) : ‖F18.rootErrors L β F b c f g‖ₑ ≤ ct L F b c (roots L β F f g) := by
  apply ct_le
  intro x y
  have hm : Measurable fun ω => finLift (fun B => ‖f B y‖ₑ) (clusterOff F ω x) :=
    (Auxiliary59.measurable_finLift_ennreal _).comp (Auxiliary47.measurable_clusterOff' F x)
  rw [roots, root, root, ← lintegral_add_left hm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω =>
    (eNorm_add_le ..).trans ?_)
  unfold finLift
  split_ifs <;> simp
theorem seedH_le : ‖F18.rhoHSeed L β F‖ₑ ≤ ∑ b ∈ F, ∑ c ∈ F, ct L F b c (seedH L β F) := by
  refine (eNorm_sum_le ..).trans (Finset.sum_le_sum fun b _ =>
    (eNorm_sum_le ..).trans (Finset.sum_le_sum fun c _ => ?_))
  unfold seedH
  rw [ct_add]
  exact (eNorm_add_le ..).trans (add_le_add (roots_le ..)
    (merger_le F b c _ _ (fun B => change_le F b c B 1)))
theorem off_add (g h : Shape → ℝ≥0∞) : off L β F (fun B => g B + h B) = off L β F g + off L β F h := by
  rw [off, off, off, ← lintegral_add_left (off_meas F L g)]
  refine lintegral_congr fun ω => ?_
  rw [← tsum_add]
  refine tsum_congr fun B => ?_
  unfold finLift
  split <;> simp [mul_add]
theorem seedM_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ‖F.card * F18.rhoHSeed L β F + ∑ b ∈ F, ∑ c ∈ F,
        (|(attachMoment L β F 1).toReal - gx L β * F.card| * clockDeficit L β F 1 1 b c +
          F18.mergerError L β F (fun B => B.card * F18.deficitChange L β F B 1 b c +
            F18.deficitChange L β F B 2 b c) + F18.rootErrors L β F b c (left L β F 2) (right L β F))‖ₑ ≤
      ∑ b ∈ F, ∑ c ∈ F, ct L F b c (seedM L β F) := by
  conv_rhs =>
    arg 2; ext b; arg 2; ext c; unfold seedM; rw [ct_add, ct_mul]
  conv_rhs => simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (eNorm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Nat.abs_cast, ENNReal.ofReal_natCast]
    exact mul_le_mul_right (seedH_le F) _
  refine (eNorm_sum_le ..).trans (Finset.sum_le_sum fun b _ =>
    (eNorm_sum_le ..).trans (Finset.sum_le_sum fun c _ => ?_))
  rw [ct_add, ct_add]
  refine (eNorm_add_le ..).trans (add_le_add ((eNorm_add_le ..).trans
    (add_le_add ?_ ?_)) (roots_le ..))
  · have he : (attachMoment L β F 1).toReal = (offAttachMoment L β ∅ F 1).toReal := by
      exact congrArg (fun U : Shape => (∑' x : Out U, ENNReal.ofReal (attachWeight L F x) *
        offMoment L β U 1 x).toReal) (Finset.empty_union F).symm
    rw [he, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_abs]
    simp only [ENNReal.ofReal_mul (abs_nonneg _), ct_mul]
    apply mul_le_mul_right
    exact ct_le F b c _ _ fun x y => by
      erw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ((deficit_positivity hL hb).1 F 1 1 le_rfl le_rfl x y)]
  · apply merger_le
    intro B
    rw [ct_add, ct_mul]
    refine (eNorm_add_le ..).trans (add_le_add ?_ (change_le ..))
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Nat.abs_cast, ENNReal.ofReal_natCast]
    exact mul_le_mul_right (change_le ..) _
abbrev avg (L : ℕ) (β : ℝ≥0) (f : Shape → Test) := rootBracket L β fun _ => finLift fun D => ∑ b ∈ D, ∑ c ∈ D, ct L D b c (f D)
theorem path_one (L : ℕ) (β : ℝ≥0) (f : Tuple 1 → Test) : path L β f = avg L β (fun F => f fun _ => F) := by
  refine lintegral_congr fun ω => ?_
  simp only [finLift]
  split
  · rename_i hf
    rw [tsum_eq_single ⟨fun _ => hf.toFinset, ⟨fun _ => ⟨0,hf.coe_toFinset.symm⟩,
      fun _ _ _ => Subsingleton.elim _ _, by simp⟩⟩]
    · have hu : pathUnion (fun _ : Fin 1 => hf.toFinset) = hf.toFinset := by
        simp [pathUnion, Finset.univ_unique]
      simp only [pathWeight_one, one_mul, row, ENNReal.coe_one]
      exact congrArg (fun U => (∑ b ∈ hf.toFinset, ∑ c ∈ hf.toFinset,
        ct L U b c (f fun _ => hf.toFinset)) / vol ω) hu
    · rintro ⟨A,hA⟩ hne
      have h : A = fun _ => hf.toFinset := funext fun j => by
        rw [Subsingleton.elim j 0]; exact Finset.coe_injective hA.2.2
      exact absurd (Subtype.ext h) hne
  · rfl
theorem avg_le {f : Shape → ℝ} {g : Shape → Test}
    (h : ∀ F, ‖f F‖ₑ ≤ ∑ b ∈ F, ∑ c ∈ F, ct L F b c (g F)) :
    ‖clusterAverageReal L β (finLift f)‖ₑ ≤ avg L β g := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => ?_)
  by_cases ht : (cluster ω 0).Finite
  · obtain ⟨B,hB⟩ := ht.exists_finset_coe
    have hn := zero_lt_one.trans_le (one_le_encard_cluster ω)
    rw [← hB] at hn ⊢
    have hf : (B : Set Site).encard.toENNReal ≠ ⊤ := by simp
    dsimp only
    rw [finLift_coe,finLift_coe, Real.eNorm_eq_ofReal_abs, abs_div,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hn.ne' hf),
      ENNReal.ofReal_toReal hf, ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.div_le_div_right (h B) _
  · simp [finLift,ht]

theorem ray_zero (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    markRayleigh L β (Auxiliary580.θ 0) = 1 := by
  have hz : Auxiliary580.θ 0 = 0 := by ext; simp [Auxiliary580.θ]
  rw [hz, markRayleigh, Auxiliary2966.phi_at_zero hb, Complex.ofReal_one, div_one, volumeBiasedComplex]
  trans (volumeBiasedReal L β (finLift (attachRate L β 1)) : ℂ)
  · rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [Auxiliary75.cluster_finite hb] with ω hf
    have hx := Auxiliary75.mark_zero _ hf ⟨0, mem_cluster_self ω 0⟩
    obtain ⟨A,hA⟩ := hf.exists_finset_coe
    rw [hx, ← hA, Auxiliary75.contact_zero hL hb, finLift_coe]
    simp
  · rw [(attachment_normalization hL hb).2.2.2.1, Complex.ofReal_one]
theorem del_zero (hb : (β : ℝ≥0∞) < criticalIntensity L) (U B : Shape) (v : Site) :
    phasedDeletionIncrement L β U B v 0 = (momentDeletionIncrement L β U B 1 v : ℂ) := by
  have he (F : Shape) := (Auxiliary543.site_mean (Auxiliary47.offMoment_lt_top hb F 1 v) 0).2
  have ht (F : Shape) : (∫ ω, finLift (fourierVolume 0) (clusterOff F ω v)
      ∂percolationMeasure L β) = ((offMoment L β F 1 v).toReal : ℂ) := by
    have hf := Auxiliary47.offMoment_lt_top hb F 1 v
    rw [← (he F).tsum_eq, Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff] at hf
    rw [ENNReal.tsum_toReal_eq (fun y => ((le_tsum _ y).trans_lt hf).ne), Complex.ofReal_tsum]
    simp [F16.latticePhase]
  rw [momentDeletionIncrement, Complex.ofReal_sub, show ((1 : ℕ+) : ℕ) = 1 from rfl,
    ← ht, ← ht, ← ((he U).sub (he (U ∪ B))).tsum_eq]
  simp only [phasedDeletionIncrement, Complex.ofReal_sub, mul_sub]
theorem h_zero (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F B : Shape) (v : Site) :
    ENNReal.ofReal (H L β 0 F B v) = rr L β 1 F v B := by
  have he (x : Site) :
      (∑' y, F16.latticePhase (0 : Space) y * ((twoPointOff L β (F ∪ B) x y).toReal : ℂ)) =
        ((offMoment L β (F ∪ B) 1 x).toReal : ℂ) := by
    have hf := Auxiliary47.offMoment_lt_top hb (F ∪ B) 1 x
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff] at hf ⊢
    rw [ENNReal.tsum_toReal_eq (fun y => ((le_tsum _ y).trans_lt hf).ne), Complex.ofReal_tsum]
    simp [F16.latticePhase]
  rw [H, neg_zero, ray_zero hL hb, mul_one, fourierVolume_zero, del_zero hb, rr, R,
    ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, off_eq hb F B 1, Complex.ofReal_mul (gx L β) (B.card : ℝ),
    Complex.ofReal_natCast]
  simp_rw [he]
  rw [tsum_eq_sum (s := Auxiliary47.attachCandidates L B)
    (fun x hx => by simp [Auxiliary47.attachWeight_zero_of_notMem L B x hx]), Auxiliary891.mean hb,
    Complex.norm_of_nonneg (ink_pos hb ..)]
  rfl
theorem d_zero (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape) (x y : Site) :
    d L β 0 F x y = (offDeficit L β F 1 1 x y : ℂ) := by
  obtain ⟨hs,he⟩ := (deficit_positivity hL hb).2.2.1 F x y
  rw [he, hs.tsum_prod]
  simp [d, F16.latticePhase, Complex.ofReal_tsum]
/-- The nonnegative attachment kernel. -/
abbrev J (L : ℕ) (F : Shape) (x : Site) := ENNReal.ofReal (attachWeight L F x)
abbrev D (L : ℕ) (β : ℝ≥0) (m : ℕ) (A B : Set Site) :=
  finLift (fun a => finLift (fun b =>
    (∑' x, J L a x * (offMoment L β a m x - offMoment L β (a ∪ b) m x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * a.card)) B) A
abbrev opposite12 (L : ℕ) (β : ℝ≥0) (A B : Set Site) := D L β 1 B A * D L β 2 A B
abbrev momentRatio (L : ℕ) (β : ℝ≥0) (Q : ℕ) := (volumeMoment L β (Q + 2)).toReal / (chiReal L β * zetaReal L β ^ (Q + 1))

theorem cap_pt (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Shape) (hA : A.Nonempty) (hB : B.Nonempty) {t : ℝ} (ht : 0 < t) (Q : ℕ) :
    opposite12 L β A B ≤ ENNReal.ofReal (2 * t) * (D L β 1 B A * D L β 1 A B) +
      ENNReal.ofReal (momentRatio L β Q * (t⁻¹)^Q / flowG L β ^ 2) := by
  have hg := Auxiliary243.flowG_pos hL hb
  have hx := chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hz := zpos hb
  have hm : volumeMoment L β (Q + 2) = ENNReal.ofReal (momentRatio L β Q *
      (chiReal L β * zetaReal L β ^ (Q + 1))) := by
    rw [momentRatio,div_mul_cancel₀ _ (by positivity),ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne]
  have hd : D L β 1 A B = ENNReal.ofReal (contactLoss L β 1 A B) := by
    have ha := Finset.card_pos.mpr hA
    rw [D,finLift_coe,finLift_coe,Auxiliary274.vm_eq hb _ (.inl rfl),contactLoss,← mul_assoc,
      ENNReal.ofReal_div_of_pos (by positivity),← Auxiliary274.ell_eq hL hb _ one_ne_zero]
  have h₂ : D L β 2 A B ≤ ENNReal.ofReal (2 * t) * D L β 1 A B +
      ENNReal.ofReal (momentRatio L β Q * (t⁻¹)^Q / flowG L β) := by
    refine (Auxiliary274.loss_le hL hb hg 2 (.inr rfl) A B).trans ?_
    rw [finLift_coe,finLift_coe,hd]
    refine (ENNReal.ofReal_le_ofReal (Auxiliary415.loss_ineq hL hb (volumeMoment_lt_top hb _)
      (volumeMoment_lt_top hb _) ht.le A B hA)).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    exact add_le_add_right (ENNReal.ofReal_toReal_le.trans (Auxiliary415.rho_le hL β A ht Q hg hx hz hm)) _
  have h₁ : D L β 1 B A ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
    have hbc := Finset.card_pos.mpr hB
    rw [D,finLift_coe,finLift_coe, Auxiliary274.vm_eq hb _ (.inl rfl),Nat.sub_self,pow_zero,mul_one,
      ENNReal.div_le_iff (by positivity) (by finiteness)]
    refine (tsum_le_tsum fun x => mul_le_mul_right tsub_le_self (J L B x)).trans
      ((Auxiliary415.tsum_weight_off_le hL β B B one_ne_zero).trans_eq ?_)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_toReal (volumeMoment_lt_top hb 1).ne,
      Auxiliary274.vm_eq hb _ (.inl rfl),Nat.sub_self,pow_zero,mul_one,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  refine (mul_le_mul_right h₂ (D L β 1 B A)).trans ?_
  rw [mul_add,mul_left_comm]
  refine add_le_add_right ((mul_le_mul_left h₁ _).trans_eq ?_) _
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

theorem cap_arith {d c C g G z : ℝ} {Q : ℕ} (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 < c)
    (hC : 0 < C) (hg : 0 < g) (hG : g * d ^ (0.287 : ℝ) ≤ G) (hz : 0 ≤ z)
    (hQ : c / 2 + 2 ≤ c / 2 * Q) :
    5 * (C * d ^ c) + 4 * (2 * d ^ (-(c/2)) * (C * d ^ c) + z * (d ^ (-(c/2)))⁻¹ ^ Q / G ^ 2 / d)
      ≤ (13 * C + 4 * (z / g ^ 2)) * d ^ (c / 2) := by
  have h₁ : d ^ c ≤ d ^ (c / 2) := Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith)
  have h₂ : d ^ (-(c/2)) * d ^ c = d ^ (c/2) := by rw [← Real.rpow_add hd]; ring_nf
  have h₃ : (d ^ (-(c/2)))⁻¹ ^ Q ≤ d ^ (c/2) * (d ^ (0.287 : ℝ)) ^ 2 * d := by
    rw [← Real.rpow_neg hd.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hd.le,
      ← Real.rpow_natCast (d ^ (0.287 : ℝ)), ← Real.rpow_mul hd.le, ← Real.rpow_add hd, ← Real.rpow_add_one hd.ne']
    apply Real.rpow_le_rpow_of_exponent_ge hd hd'; push_cast; linarith
  have h₄ : z * (d ^ (-(c/2)))⁻¹ ^ Q / G ^ 2 / d ≤ z / g ^ 2 * d ^ (c / 2) := by
    have hp := Real.rpow_pos_of_pos hd (0.287 : ℝ)
    calc _ ≤ z * (d ^ (c/2) * (d ^ (0.287 : ℝ)) ^ 2 * d) / (g * d ^ (0.287 : ℝ)) ^ 2 / d := by gcongr
         _ = _ := by field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ hC.le, congrArg (C * ·) h₂, h₄]
end
end Auxiliary1100
end Z6
