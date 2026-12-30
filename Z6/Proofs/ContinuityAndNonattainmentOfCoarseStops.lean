module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Assembly.PhiBounds
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux

/-! # Continuity and strict entry bounds for the coarse stopping quantities -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary386

noncomputable section

open Auxiliary77 (Site Shape rep shift)
open scoped lp Pointwise

private abbrev Mark := Set Site → ℂ

private def Moves {L : ℕ} (p : Point L) (f : Mark) : Prop :=
  ∀ A : Shape, ∀ z : Site, f (shift A z).1 = mFourier z p.2 * f A.1

private theorem covariant_of_moves {L : ℕ} {p : Point L} {f : Mark}
    (h : Moves p f) (h₀ : f ∅ = 0) : IsCovariant p.2 f := by
  intro S hS z
  obtain ⟨A, rfl⟩ := hS.exists_finset_coe
  by_cases hA : A.Nonempty
  · convert h ⟨A, hA⟩ z using 2
    rw [Auxiliary120.coe_shift]
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm z]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hA
    simp only [Finset.coe_empty, Set.vadd_set_empty, h₀, mul_zero]

private def size {L : ℕ} (p : Point L) (f : Mark) : ℝ≥0∞ :=
  (volumeBiased L p.1 (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)

private def Agrees {L : ℕ} (p : Point L) (f : Mark) (x : H Shape) : Prop :=
  ∀ A : Shape, w L p.1 A ≠ 0 → sqrtWeight L p.1 A * f A.1 = x A

private def Supported {L : ℕ} (p : Point L) (x : H Shape) : Prop :=
  ∀ A : Shape, w L p.1 A = 0 → x A = 0

private theorem sqrtWeight_ne {L : ℕ} {b : ℝ≥0} {A : Shape} (h : w L b A ≠ 0) :
    sqrtWeight L b A ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (w_nonneg ..) h.symm))

private theorem sqrtWeight_mul_self (L : ℕ) (b : ℝ≥0) (A : Shape) :
    sqrtWeight L b A * sqrtWeight L b A = (w L b A : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (w_nonneg ..)]

private theorem energy_eq {L : ℕ} {p : Point L} {f : Mark} (hf : Moves p f) :
    (∑' A : Shape, ENNReal.ofReal (w L p.1 A) * ‖f A.1‖ₑ ^ 2) =
      volumeBiased L p.1 (fun A => ‖f A‖ₑ ^ 2) := by
  apply Auxiliary120.square_sum p.1.property.2
  intro A
  rw [rep, hf, norm_mul, Auxiliary77.phase_norm, one_mul]

private theorem weighted_le {L : ℕ} {p : Point L} {f : Mark} {x : H Shape}
    (h : Agrees p f x) (A : Shape) :
    w L p.1 A * ‖f A.1‖ ^ 2 ≤ ‖x A‖ ^ 2 := by
  by_cases hA : w L p.1 A = 0
  · simp [hA]
  · rw [← h A hA, norm_mul, mul_pow, sqrtWeight_sq]

private theorem sq_of_agrees {L : ℕ} {p : Point L} {f : Mark} {x : H Shape} (h : Agrees p f x) :
    Auxiliary77.sqIntegrable (w L p.1) (fun A => f A.1) :=
  (lp_two_sum x).summable.of_nonneg_of_le
    (fun _ => mul_nonneg (w_nonneg ..) (sq_nonneg _)) (weighted_le h)

private theorem size_of_agrees {L : ℕ} {p : Point L} {f : Mark} {x : H Shape}
    (hf : Moves p f) (h : Agrees p f x) :
    size p f ≤ ‖x‖ₑ ∧ (Supported p x → size p f = ‖x‖ₑ) := by
  let g : Shape → ℝ := fun A => w L p.1 A * ‖f A.1‖ ^ 2
  have hgn : ∀ A, 0 ≤ g A := fun _ => mul_nonneg (w_nonneg ..) (sq_nonneg _)
  have hs : Summable g := sq_of_agrees h
  have he : ENNReal.ofReal (∑' A, g A) = volumeBiased L p.1 (fun A => ‖f A‖ₑ ^ 2) := by
    rw [← energy_eq hf, ENNReal.ofReal_tsum_of_nonneg hgn hs]
    exact tsum_congr fun A => by
      simp only [g, ENNReal.ofReal_mul (w_nonneg ..), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hx : (ENNReal.ofReal (‖x‖ ^ 2)) ^ (1 / 2 : ℝ) = ‖x‖ₑ := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [ofReal_norm]
  unfold size
  rw [← he, ← hx]
  refine ⟨ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (hasSum_le (weighted_le h) hs.hasSum (lp_two_sum x))) (by norm_num), ?_⟩
  intro hx
  congr 2
  have hh (A : Shape) : g A = ‖x A‖ ^ 2 := by
    by_cases hA : w L p.1 A = 0
    · simp [g, hA, hx A hA]
    · rw [← h A hA, norm_mul, mul_pow, sqrtWeight_sq]
  exact (tsum_congr hh).trans (lp_two_sum x).tsum_eq

private def weightedVec {L : ℕ} (p : Point L) (f : Mark)
    (hf : Auxiliary77.sqIntegrable (w L p.1) (fun A => f A.1)) : H Shape :=
  ⟨fun A => sqrtWeight L p.1 A * f A.1, lp_two_mk _ (by
    simpa only [norm_mul, mul_pow, sqrtWeight_sq] using (show Summable (fun A : Shape => w L p.1 A * ‖f A.1‖ ^ 2) from hf))⟩

private theorem weightedVec_agrees {L : ℕ} (p : Point L) (f : Mark)
    (hf : Auxiliary77.sqIntegrable (w L p.1) (fun A => f A.1)) :
    Agrees p f (weightedVec p f hf) := fun _ _ => rfl

private theorem weightedVec_support {L : ℕ} (p : Point L) (f : Mark)
    (hf : Auxiliary77.sqIntegrable (w L p.1) (fun A => f A.1)) :
    Supported p (weightedVec p f hf) := by
  intro A h
  simp [weightedVec, sqrtWeight, h]

private theorem front_sq {L : ℕ} {p : Point L} (f : clusterHilbert L p.1 p.2) :
    Auxiliary77.sqIntegrable (w L p.1) (fun A => f.1 A.1) := by
  have hm := fun A z => Auxiliary120.eval_shift f.2.1 A z
  refine (Auxiliary120.weighted_square_eq (w_nonneg L p.1) ?_).1
  rw [energy_eq hm]
  simpa only [eNorm_eq_nnNorm] using f.2.2.ne

private def liftShape {L : ℕ} (p : Point L) (x : H Shape) : Mark :=
  finLift fun C => if h : C.Nonempty then
    let A : Shape := ⟨C,h⟩
    mFourier (Auxiliary120.anchor A) p.2 * (x (rep Auxiliary120.anchor A) /
      sqrtWeight L p.1 (rep Auxiliary120.anchor A))
  else 0

private theorem lift_cov {L : ℕ} (p : Point L) (x : H Shape) : IsCovariant p.2 (liftShape p x) := by
  apply covariant_of_moves
  · intro A z
    simp only [liftShape, finLift_coe, dite_eq_left (shift A z).2, dite_eq_left A.2]
    change mFourier (Auxiliary120.anchor (shift A z)) p.2 * (x (rep Auxiliary120.anchor (shift A z)) / _) =
      mFourier z p.2 * (mFourier (Auxiliary120.anchor A) p.2 * (x (rep Auxiliary120.anchor A) / _))
    rw [Auxiliary77.rep_shift Auxiliary120.anchor_covariant, Auxiliary120.anchor_covariant, mFourier_add]
    ring
  · unfold liftShape
    rw [← Finset.coe_empty (α := Site), finLift_coe]
    simp

private theorem lift_agrees {L : ℕ} (p : Point L) (x : H Shape) : Agrees p (liftShape p x) x := by
  intro A h
  have hA : rep Auxiliary120.anchor A = A := by
    by_contra hn
    exact h (Auxiliary77.weight_zero p.1.property.2 Auxiliary120.anchor_covariant A hn)
  rw [liftShape, finLift_coe, dite_eq_left A.2]
  change sqrtWeight L p.1 A * (mFourier (Auxiliary120.anchor A) p.2 *
    (x (rep Auxiliary120.anchor A) / sqrtWeight L p.1 (rep Auxiliary120.anchor A))) = x A
  rw [Auxiliary77.anchor_eq_zero Auxiliary120.anchor_covariant hA, hA, mFourier_zero, ContinuousMap.one_apply, one_mul]
  field_simp [sqrtWeight_ne h]

private theorem lift_mem {L : ℕ} (p : Point L) (x : H Shape) : liftShape p x ∈ clusterHilbert L p.1 p.2 := by
  refine ⟨lift_cov p x, ?_⟩
  have hf := fun A z => Auxiliary120.eval_shift (lift_cov p x) A z
  simp only [← eNorm_eq_nnNorm]
  rw [← energy_eq hf]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (w_nonneg ..)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (w_nonneg ..) (sq_nonneg _))
    (sq_of_agrees (lift_agrees p x))]
  exact ENNReal.ofReal_lt_top

private abbrev block (L : ℕ) (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)

private theorem block_shape_eq {L : ℕ} (hL : 1 ≤ L) (p : Point L)
    {f : Mark} (hf : IsCovariant p.2 f) (hs : Auxiliary77.sqIntegrable (w L p.1) (fun A => f A.1))
    (A : Shape) :
    Auxiliary77.operate (w L p.1) (Auxiliary77.kernel L p.1 p.2) (fun C => f C.1) A = block L p.1 f A.1 := by
  have hG := Auxiliary243.flowG_pos hL p.1.property.2
  have hM (A C : Shape) : ‖Auxiliary120.mixed L p.1 p.2 A C‖ ≤ 1 := by
    rw [Auxiliary120.mixed]
    simp_rw [Auxiliary120.contact_eq]
    exact Auxiliary120.restricted_kernel_bound hL p.1.property.2 p.2 (Auxiliary77.contact L p.1)
      (Auxiliary77.contact_nonneg L p.1) (fun _ _ => le_rfl) A C
  have h := Auxiliary120.block_shape p.1.property.2 hG Auxiliary120.anchor p.2 f hf hs hM
    (fun A => block_identity hf hG A) A
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hG.ne'))
  refine Eq.trans ?_ h
  unfold Auxiliary77.operate
  rw [← tsum_mul_left]
  refine tsum_congr fun C => ?_
  rw [Auxiliary120.mixed_kernel hG]
  ring

private theorem block_moves {L : ℕ} (hL : 1 ≤ L) (p : Point L)
    {f : Mark} (hf : IsCovariant p.2 f) (hs : Auxiliary77.sqIntegrable (w L p.1) (fun A => f A.1)) :
    Moves p (block L p.1 f) := by
  intro A z
  rw [← block_shape_eq hL p hf hs, ← block_shape_eq hL p hf hs]
  unfold Auxiliary77.operate
  rw [← tsum_mul_left]
  refine tsum_congr fun C => ?_
  have h := Auxiliary77.kernel_translate L p.1 p.2 A C z 0
  rw [Auxiliary77.shift_zero, sub_zero] at h
  rw [h]
  ring

private theorem block_support {L : ℕ} (hL : 1 ≤ L) (p : Point L) (x : H Shape) :
    Supported p (blockOp hL p x) := by
  intro A hA
  simp only [block_apply, sqrtWeight, hA, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, tsum_zero]

private theorem block_agrees {L : ℕ} (hL : 1 ≤ L) (p : Point L)
    {f : Mark} {x : H Shape} (hf : IsCovariant p.2 f) (hx : Agrees p f x) :
    Agrees p (block L p.1 f) (blockOp hL p x) := by
  intro A _
  rw [block_apply, ← block_shape_eq hL p hf (sq_of_agrees hx), Auxiliary77.operate, ← tsum_mul_left]
  refine tsum_congr fun C => ?_
  by_cases hC : w L p.1 C = 0
  · simp [sqrtWeight, hC]
  · rw [← hx C hC, ← sqrtWeight_mul_self]
    ring

private abbrev unitMark {L : ℕ} (p : Point L) := normalizedMark L p.1 p.2

private theorem mark_moves {L : ℕ} (p : Point L) : Moves p (unitMark p) := by
  intro A z
  simp only [unitMark, normalizedMark, Auxiliary77.mark_translate, mul_div_assoc]

private theorem mark_sq {L : ℕ} (hL : 1 ≤ L) (p : Point L) :
    HasSum (fun A : Shape => w L p.1 A * ‖unitMark p A.1‖ ^ 2) 1 := by
  have h := phi_bounds hL p.1.property.2 p.2
  exact Auxiliary77.unit_hasSum p.1.property.2 p.2 (h.2.2.1.trans_le h.2.2.2)
    (fourier_mark_norm p.1.property.2 p.2) Auxiliary120.anchor

private def uVec {L : ℕ} (hL : 1 ≤ L) (p : Point L) : H Shape :=
  weightedVec p (unitMark p) (mark_sq hL p).summable

private theorem uVec_norm {L : ℕ} (hL : 1 ≤ L) (p : Point L) : ‖uVec hL p‖ = 1 := by
  have h := lp_two_sum (uVec hL p)
  simp only [uVec, weightedVec, norm_mul, mul_pow, sqrtWeight_sq] at h
  have he := h.unique (mark_sq hL p)
  change ‖uVec hL p‖ ^ 2 = 1 at he
  nlinarith only [he, norm_nonneg (uVec hL p)]

private theorem uVec_continuous {L : ℕ} (hL : 1 ≤ L)
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤) :
    Continuous (uVec hL) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hφ : ContinuousAt (fun q : Point L => phi L q.1 q.2) p :=
    ContinuousAt.comp' (f := fun q : Point L => (q.1.val,q.2))
      (phi_at hχ p.1.property p.2)
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt)
  have hpos (q : Point L) : 0 < phi L q.1 q.2 :=
    let h := phi_bounds hL q.1.property.2 q.2
    h.2.2.1.trans_le h.2.2.2
  have hu (A : Shape) : ContinuousAt (fun q : Point L => unitMark q A.1) p := by
    unfold unitMark normalizedMark
    have hm : ContinuousAt (fun q : Point L => fourierMark q.2 A.1) p := by
      have ht (q : Point L) : (∑' x : (A.1 : Set Site), mFourier (x : Site) q.2) =
          ∑ z ∈ A.1, mFourier z q.2 := Finset.tsum_subtype' A.1 (fun z : Site => mFourier z q.2)
      simp only [fourierMark, ht]
      exact continuousAt_const.mul (continuousAt_sum _ fun z _ =>
        (mFourier z).continuous.continuousAt.comp (continuous_snd.continuousAt (x := p)))
    exact hm.div (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp hφ))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hpos p)))
  let D := (phi L p.1 p.2)⁻¹ + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (inv_nonneg.mpr (hpos p).le) zero_lt_one
  refine continuous_lp_two (uVec hL) (fun q A => w L q.1 A)
    (fun q => Auxiliary77.weight_hasSum q.1.property.2 Auxiliary120.anchor) (w_on_point_at p) ?_ hD ?_
  · intro A
    exact (sqrtWeight_at p A).mul (hu A)
  · have he : ∀ᶠ q : Point L in 𝓝 p, (phi L q.1 q.2)⁻¹ ≤ D :=
      ((hφ.inv₀ (hpos p).ne').eventually (gt_mem_nhds (by dsimp [D]; linarith))).mono fun _ h => h.le
    filter_upwards [he] with q hq A
    simp only [uVec, weightedVec, norm_mul, mul_pow, sqrtWeight_sq]
    rw [mul_comm D]
    apply mul_le_mul_of_nonneg_left _ (w_nonneg ..)
    simp only [unitMark, normalizedMark, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hpos q).le]
    exact ((div_le_div_of_nonneg_right (by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le q.2 A.1) 2)
      (hpos q).le).trans_eq (one_div _)).trans hq

private def projOp {L : ℕ} (hL : 1 ≤ L) (p : Point L) : H Shape →L[ℂ] H Shape :=
  InnerProductSpace.rankOne ℂ (uVec hL p) (uVec hL p)

private def perpOp {L : ℕ} (hL : 1 ≤ L) (p : Point L) : H Shape →L[ℂ] H Shape :=
  ContinuousLinearMap.id ℂ _ - projOp hL p

private abbrev perp {L : ℕ} (p : Point L) (f : Mark) := f - markProjection L p.1 p.2 f

private theorem proj_support {L : ℕ} (hL : 1 ≤ L) (p : Point L) (x : H Shape) :
    Supported p (projOp hL p x) := by
  intro A hA
  have hu : uVec hL p A = 0 := weightedVec_support p (unitMark p) (mark_sq hL p).summable A hA
  rw [projOp, InnerProductSpace.rankOne_apply]
  change inner ℂ (uVec hL p) x * uVec hL p A = 0
  rw [hu, mul_zero]

private theorem proj_agrees {L : ℕ} (hL : 1 ≤ L) (p : Point L) {f : Mark} {x : H Shape}
    (hf : Moves p f) (hx : Agrees p f x) :
    Agrees p (markProjection L p.1 p.2 f) (projOp hL p x) := by
  have hi : inner ℂ (uVec hL p) x = clusterInner L p.1 (unitMark p) f := by
    rw [lp.inner_eq_tsum, ← Auxiliary120.anchored_pairing p.1.property.2 Auxiliary120.anchor p.2
      (unitMark p) f (mark_moves p) hf (mark_sq hL p).summable (sq_of_agrees hx), Auxiliary77.pairing]
    refine tsum_congr fun A => ?_
    change x A * conj (sqrtWeight L p.1 A * unitMark p A.1) = _
    by_cases hA : w L p.1 A = 0
    · simp [sqrtWeight, hA]
    · rw [← hx A hA, map_mul, Complex.conj_ofReal, ← sqrtWeight_mul_self]
      ring
  intro A _
  rw [projOp, InnerProductSpace.rankOne_apply, hi]
  change sqrtWeight L p.1 A * (clusterInner L p.1 (unitMark p) f * unitMark p A.1) =
    clusterInner L p.1 (unitMark p) f * (sqrtWeight L p.1 A * unitMark p A.1)
  ring

private theorem perp_agrees {L : ℕ} (hL : 1 ≤ L) (p : Point L) {f : Mark} {x : H Shape}
    (hf : Moves p f) (hx : Agrees p f x) : Agrees p (perp p f) (perpOp hL p x) := by
  intro A hA
  change sqrtWeight L p.1 A * (f A.1 - markProjection L p.1 p.2 f A.1) =
    x A - projOp hL p x A
  rw [mul_sub, hx A hA, proj_agrees hL p hf hx A hA]

private theorem perp_moves {L : ℕ} {p : Point L} {f : Mark} (hf : Moves p f) : Moves p (perp p f) := by
  intro A z
  simp only [Pi.sub_apply, markProjection, hf A z, mark_moves p A z, unitMark]
  ring

private theorem perp_cov {L : ℕ} {p : Point L} {f : Mark} (hf : IsCovariant p.2 f) :
    IsCovariant p.2 (perp p f) := by
  intro S hS z
  have hu : IsCovariant p.2 (unitMark p) := covariant_of_moves (mark_moves p) (by
    simp [unitMark, normalizedMark, fourierMark])
  simp only [Pi.sub_apply, markProjection, hf S hS z, hu S hS z, unitMark]
  ring

private theorem norm_bridge {L : ℕ} (p : Point L) (F : Mark → Mark) (U : H Shape →L[ℂ] H Shape)
    (hU : ∀ x, Supported p (U x))
    (h : ∀ f x, IsCovariant p.2 f → Agrees p f x → Moves p (F f) ∧ Agrees p (F f) (U x)) :
    F22.clusterOperatorNorm L p.1 p.2 F = ‖U‖ₑ := by
  let S := F22.clusterOperatorNorm L p.1 p.2 F
  have hle : S ≤ ‖U‖ₑ := by
    unfold S F22.clusterOperatorNorm
    apply iSup_le
    intro f
    apply iSup_le
    intro hf
    let x := weightedVec p f.1 (front_sq f)
    have hx := weightedVec_agrees p f.1 (front_sq f)
    obtain ⟨hm, ha⟩ := h f.1 x f.2.1 hx
    have he := (size_of_agrees (fun A z => Auxiliary120.eval_shift f.2.1 A z) hx).2
      (weightedVec_support p f.1 (front_sq f))
    change size p f.1 ≤ 1 at hf
    have hx₁ : ‖x‖ ≤ 1 := by
      have := he ▸ hf
      rw [← ofReal_norm, ← ENNReal.ofReal_one] at this
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this
    refine (size_of_agrees hm ha).1.trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (U.unit_le_opNorm x hx₁)
  refine le_antisymm hle ?_
  change ‖U‖ₑ ≤ S
  have hs : S ≠ ⊤ := ne_top_of_le_ne_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top) hle
  rw [← ENNReal.ofReal_toReal hs, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg
  intro x hx
  let f : clusterHilbert L p.1 p.2 := ⟨liftShape p x, lift_mem p x⟩
  have hv := lift_agrees p x
  have hf : size p f.1 ≤ 1 := by
    refine ((size_of_agrees (fun A z => Auxiliary120.eval_shift f.2.1 A z) hv).1).trans ?_
    rw [← ofReal_norm, hx, ENNReal.ofReal_one]
  obtain ⟨hm, ha⟩ := h f.1 x f.2.1 hv
  have hF := (size_of_agrees hm ha).2 (hU x)
  have hu : size p (F f.1) ≤ S := le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  rw [hF, ← ofReal_norm] at hu
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hs hu

private theorem norm_block {L : ℕ} (hL : 1 ≤ L) (p : Point L) :
    F22.clusterOperatorNorm L p.1 p.2 (block L p.1) = ‖blockOp hL p‖ₑ :=
  norm_bridge p _ _ (block_support hL p) fun _ _ h hx =>
    ⟨block_moves hL p h (sq_of_agrees hx), block_agrees hL p h hx⟩

private theorem norm_both {L : ℕ} (hL : 1 ≤ L) (p : Point L) :
    F22.clusterOperatorNorm L p.1 p.2 (fun f => perp p (block L p.1 (perp p f))) =
      ‖(perpOp hL p).comp ((blockOp hL p).comp (perpOp hL p))‖ₑ := by
  apply norm_bridge
  · intro x A hA
    change blockOp hL p (perpOp hL p x) A - projOp hL p (blockOp hL p (perpOp hL p x)) A = 0
    rw [block_support hL p _ A hA, proj_support hL p _ A hA, sub_zero]
  · intro f x hf hx
    have hQ := perp_agrees hL p (fun A z => Auxiliary120.eval_shift hf A z) hx
    have hB := block_agrees hL p (perp_cov hf) hQ
    have hM := block_moves hL p (perp_cov hf) (sq_of_agrees hQ)
    exact ⟨perp_moves hM, perp_agrees hL p hM hB⟩

private theorem norm_error {L : ℕ} (hL : 1 ≤ L) (p : Point L) (a : ℝ) :
    F22.clusterOperatorNorm L p.1 p.2 (fun f => block L p.1 f - a • markProjection L p.1 p.2 f) =
      ‖blockOp hL p - a • projOp hL p‖ₑ := by
  apply norm_bridge
  · intro x A hA
    change blockOp hL p x A - (a : ℂ) * projOp hL p x A = 0
    rw [block_support hL p _ A hA, proj_support hL p _ A hA, mul_zero, sub_zero]
  · intro f x hf hx
    let hp := fun A z => Auxiliary120.eval_shift hf A z
    have hB := block_moves hL p hf (sq_of_agrees hx)
    constructor
    · intro A z
      simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, markProjection, hB A z,
        mark_moves p A z, unitMark]
      ring
    · intro A hA
      change sqrtWeight L p.1 A * (block L p.1 f A.1 - (a : ℂ) * markProjection L p.1 p.2 f A.1) =
        blockOp hL p x A - (a : ℂ) * projOp hL p x A
      rw [mul_sub, mul_left_comm _ (a : ℂ), block_agrees hL p hf hx A hA, proj_agrees hL p hp hx A hA]

private abbrev Freq := UnitAddTorus (Fin 6)

private theorem freq_cont : Continuous torusFreqNorm := by
  unfold torusFreqNorm
  fun_prop

private theorem freq_approx {R ξ : ℝ} (hR : 0 < R) (hm : R < Real.pi * ξ)
    {k : Freq} (hk : R ≤ torusFreqNorm k * ξ) {U : Set Freq} (hU : U ∈ 𝓝 k) :
    ∃ j ∈ U, R < torusFreqNorm j * ξ := by
  rcases hk.eq_or_lt with he | hlt
  · have hξ : 0 < ξ := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h)) (hR.trans hm)
    have hn : torusFreqNorm k < Real.pi := (mul_lt_mul_iff_left₀ hξ).mp (he ▸ hm)
    have hb (i : Fin 6) : ‖k i‖ < (1 / 2 : ℝ) := by
      have hs : ‖k i‖ ^ 2 ≤ ∑ j, ‖k j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖k j‖) (Finset.mem_univ i)
      have h := Real.sq_sqrt (show 0 ≤ ∑ j, ‖k j‖ ^ 2 from
        Finset.sum_nonneg fun j _ => sq_nonneg ‖k j‖)
      unfold torusFreqNorm at hn
      have hh : Real.sqrt (∑ j, ‖k j‖ ^ 2) < (1 / 2 : ℝ) := by
        by_contra! hc
        exact (not_lt_of_ge (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hc)])) hn
      refine lt_of_le_of_lt ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_) hh
      rwa [h]
    have lift (i : Fin 6) : ∃ v : ℝ, |v| ≤ 1 / 2 ∧ (v : UnitAddCircle) = k i := by
      have h : k i ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (-(1 / 2)) (-(1 / 2) + 1) := by
        rw [AddCircle.coe_image_Icc_eq (p := 1) (a := -(1 / 2))]
        exact mem_univ _
      obtain ⟨v, hv, hv'⟩ := h
      exact ⟨v, abs_le.mpr ⟨hv.1, by linarith [hv.2]⟩, hv'⟩
    choose v hv hkv using lift
    have hnorm (i : Fin 6) : ‖k i‖ = |v i| := by
      rw [← hkv i]
      exact (AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).mpr (by simpa using hv i)
    let ray (s : ℝ) : Freq := fun i => (↑(s * v i) : UnitAddCircle)
    have hray : Continuous ray := continuous_pi fun i =>
      (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_id.mul_const (v i))
    have heq : ray 1 = k := funext fun i => by simpa [ray] using hkv i
    have hnear : ∀ᶠ s : ℝ in 𝓝 1, ∀ i, |s * v i| < 1 / 2 := by
      apply eventually_all.mpr
      intro i
      exact (continuous_id.mul_const (v i)).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa only [id_eq, one_mul, ← hnorm i] using hb i))
    have hu : ∀ᶠ s : ℝ in 𝓝 1, ray s ∈ U :=
      hray.tendsto 1 (show U ∈ 𝓝 (ray 1) by rwa [heq])
    obtain ⟨s, hs, hsU, hsb⟩ := ((frequently_gt_nhds (1 : ℝ)).and_eventually (hu.and hnear)).exists
    have hn' (i : Fin 6) : ‖ray s i‖ = s * ‖k i‖ := by
      rw [show ray s i = (↑(s * v i) : UnitAddCircle) from rfl,
        (AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).mpr (by simpa using (hsb i).le),
        abs_mul, abs_of_pos (zero_lt_one.trans hs), ← hnorm]
    refine ⟨ray s, hsU, ?_⟩
    have he' : torusFreqNorm (ray s) = s * torusFreqNorm k := by
      simp only [torusFreqNorm, hn', mul_pow, ← Finset.mul_sum,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (zero_lt_one.trans hs).le]
      ring
    rw [he', mul_assoc, ← he]
    nlinarith only [mul_pos (sub_pos.mpr hs) hR]
  · exact ⟨k, mem_of_mem_nhds hU, hlt⟩

private theorem axis_lower : ∃ k : Freq, Real.pi ≤ torusFreqNorm k := by
  refine ⟨fun _ => ↑((1 : ℝ) / 2), ?_⟩
  have he : ‖(↑((1 : ℝ) / 2) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using (AddCircle.norm_half_period_eq (p := (1 : ℝ)))
  have h : (1 / 2 : ℝ) ^ 2 ≤ ∑ _ : Fin 6, (1 / 2 : ℝ) ^ 2 := by norm_num
  unfold torusFreqNorm
  simp only [he]
  linarith only [mul_le_mul_of_nonneg_left (by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt h)
      (show 0 ≤ 2 * Real.pi by positivity)]

private theorem continuous_tail {L : ℕ} (R : ℝ) (hR : 0 < R)
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤)
    {S : Set (PosSub L)} (hm : ∀ b ∈ S, R < Real.pi * corrLength L b.val)
    {f : Point L → ℝ≥0∞} (hf : Continuous f) :
    Continuous fun b : S => ⨆ k, ⨆ (_ : R ≤ torusFreqNorm k * corrLength L b.val.val), f (b.val,k) := by
  have hξ : Continuous fun b : S => corrLength L b.val.val := continuous_iff_continuousAt.mpr
    fun b => ContinuousAt.comp' (f := fun b : S => b.val.val) (g := corrLength L)
      (corr_at hχ b.val.property) (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hg : Continuous fun p : S × Freq => torusFreqNorm p.2 * corrLength L p.1.val.val :=
    (freq_cont.comp continuous_snd).mul (hξ.comp continuous_fst)
  let D : Set (S × Freq) := {p | R ≤ torusFreqNorm p.2 * corrLength L p.1.val.val}
  let g : S × Freq → ℝ≥0∞ := fun p => f (p.1.val,p.2)
  have hc : Continuous g := hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  apply continuous_maximum (D := D) (f := g) (isClosed_le continuous_const hg) hc
  · intro b
    obtain ⟨k, hk⟩ := axis_lower
    exact ⟨k, (hm b.val b.property).le.trans
      (mul_le_mul_of_nonneg_right hk (corrLength_nonneg L b.val.val))⟩
  · intro b k a hk ha
    obtain ⟨j, haj, hj⟩ := freq_approx hR (hm b.val b.property) hk
      (((hc.comp (continuous_const.prodMk continuous_id)).continuousAt (x := k)).eventually (lt_mem_nhds ha))
    have h₁ : ContinuousAt (fun y : S => g (y,j)) b :=
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt
    have h₂ : ContinuousAt (fun y : S => torusFreqNorm j * corrLength L y.val.val) b :=
      (hξ.continuousAt).const_mul _
    filter_upwards [h₁.eventually (lt_mem_nhds haj), h₂.eventually (lt_mem_nhds hj)] with y hy hy'
    exact ⟨j, hy'.le, hy⟩

private theorem eventually_margin (R : ℝ) (hR : 0 < R) :
    ∀ᶠ L : ℕ in atTop, ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → R < Real.pi * corrLength L b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (R / Real.pi) + 1)
  let F : Finset Site := Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))
  have ht : Tendsto (fun L : ℕ => entryS0 L / 2) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_log_rangeCount
    filter_upwards [tendsto_log_rangeCount.eventually_ge_atTop 0] with L hL
    rw [entryS0_eq]
    nlinarith only [sq_nonneg (Real.log (rangeCount L))]
  filter_upwards [ht.eventually_gt_atTop (Real.log (2 * F.card))] with L hL b hb htime
  by_contra! hc
  let t (x : Site) : ℝ := (twoPoint L b x).toReal
  let q (x : Site) : ℝ := ∑ i, (x i : ℝ) ^ 2
  have hχ := chiReal_pos (L := L) (β := (b : ℝ)) (by simpa using hb)
  have hs : HasSum t (chiReal L b) := by
    have h := (summable_twoPoint_toReal hb).hasSum
    rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L b), tsum_twoPoint, ← chiReal_coe] at h
    exact h
  have hout (x : ↑((F : Set Site)ᶜ)) : (N : ℝ) ^ 2 ≤ q x := by
    have hn : ¬ ∀ i, -(N : ℤ) ≤ x.val i ∧ x.val i ≤ N := fun h =>
      x.property (Finset.mem_Icc.mpr ⟨fun i => (h i).1, fun i => (h i).2⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hxi : (N : ℝ) ≤ |(x.val i : ℝ)| := by
      by_contra! hn
      have hh := abs_lt.mp hn
      exact hi ⟨by exact_mod_cast hh.1.le, by exact_mod_cast hh.2.le⟩
    exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) hxi 2).trans_eq (sq_abs _)).trans
      (Finset.single_le_sum (fun j _ => sq_nonneg (x.val j : ℝ)) (Finset.mem_univ i))
  have hpart : ∑ x ∈ F, t x ≤ (F.card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_one, mul_one] using
      (Finset.sum_le_sum (s := F) fun x _ => ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L b x))
  have hsplit := hs.summable.sum_add_tsum_compl (s := F)
  rw [hs.tsum_eq] at hsplit
  have hM := spatial_sum_real hb
  have htN : (N : ℝ) ^ 2 * (∑' x : ↑((F : Set Site)ᶜ), t x) ≤ (spatialSecondMoment L b).toReal := by
    rw [← tsum_mul_left, ← hM.tsum_eq]
    let g := fun x => q x * t x
    calc
      _ ≤ ∑' x : ↑((F : Set Site)ᶜ), g x :=
        ((hs.summable.subtype _).mul_left _).tsum_le_tsum
          (fun x => mul_le_mul_of_nonneg_right (hout x) ENNReal.toReal_nonneg) (hM.summable.subtype _)
      _ = ∑' x, ((F : Set Site)ᶜ).indicator g x := tsum_subtype _ _
      _ ≤ ∑' x, g x := (hM.summable.indicator _).tsum_le_tsum (fun x =>
        Set.indicator_le_self' (fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          ENNReal.toReal_nonneg) _) hM.summable
  have hξ : corrLength L b ≤ R / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by rwa [mul_comm])
  have hM' : (spatialSecondMoment L b).toReal = corrLength L b ^ 2 * chiReal L b := by
    rw [corrLength_sq, xiSqReal, Real.toNNReal_coe, div_mul_cancel₀ _ hχ.ne']
  have hN' : (R / Real.pi) ^ 2 < (N : ℝ) ^ 2 / 2 := by
    have hpos := div_pos hR Real.pi_pos
    nlinarith [sq_nonneg (N - R / Real.pi)]
  have htail : (∑' x : ↑((F : Set Site)ᶜ), t x) ≤ chiReal L b / 2 := by
    by_contra! he
    have hNp : (0 : ℝ) < N := (by positivity : 0 < 2 * (R / Real.pi) + 1).trans hN
    have hh := mul_lt_mul_of_pos_left he (sq_pos_of_pos hNp)
    rw [hM'] at htN
    have hle := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (corrLength_nonneg L b) hξ 2) hχ.le
    nlinarith only [hh, htN, hle, mul_lt_mul_of_pos_right hN' hχ]
  have hχ' : chiReal L b ≤ 2 * F.card := by linarith
  rw [flowTime] at htime
  exact (not_lt_of_ge (Real.log_le_log hχ hχ')) (hL.trans_le htime)

private theorem eventually_entry_error (C e η : ℝ) (he : 0 < e) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, C * entryJ L ^ e < η := by
  have hN : Tendsto (fun L : ℕ => (rangeCount L : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun L => ?_) (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact_mod_cast two_mul_le_rangeCount L
  have hj := tendsto_inv_atTop_zero.comp hN
  have h := ((Real.continuous_rpow_const he.le).continuousAt.tendsto.comp hj).const_mul C
  exact h.eventually (gt_mem_nhds (by simpa only [Real.zero_rpow he.ne', mul_zero] using hη))

private theorem profile_le {L : ℕ} (p : Point L) {R : ℝ} (hR : 0 < R)
    (h : R ≤ torusFreqNorm p.2 * corrLength L p.1) :
    F22.psiAtFrequency L p.1 p.2 ^ 2 ≤ (1 / (1 + R ^ 2 / 12)) ^ 2 := by
  rw [F22.psiAtFrequency, Auxiliary138.point_profile, one_div]
  have hs (s : ℝ) : 0 < 1 + s ^ 2 / 12 := by positivity
  have hh := add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hR.le h 2)
    (by norm_num : (0 : ℝ) ≤ 12)) 1
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hs _).le) ((inv_le_inv₀ (hs _) (hs R)).2 hh) 2

private theorem entry_operators {L : ℕ} (hL : 1 ≤ L) (p : Point L) {R C : ℝ}
    (hR : 0 < R) (hcut : (1 / (1 + R ^ 2 / 12)) ^ 2 < 1 / 1000)
    (hsmall : C * entryJ L ^ (1 / 288 : ℝ) ≤ 1 / 200)
    {Cb Ca Klook : ℝ} (hprof : EntryOperatorProfiles Cb Ca Klook C L)
    (ha : entryS0 L / 2 ≤ flowTime L p.1) (hb : flowTime L p.1 ≤ entryS0 L) :
    (⨆ k, F22.clusterOperatorNorm L p.1 k
        (fun f => perp (p.1,k) (block L p.1 (perp (p.1,k) f)))) < 1 / 16 ∧
      (⨆ k, ⨆ (_ : R ≤ torusFreqNorm k * corrLength L p.1),
        F22.clusterOperatorNorm L p.1 k (block L p.1)) < 1 / 100 := by
  obtain ⟨_, _, _, hlow, hhigh, _, _, _⟩ := hprof p.1 p.1.property.2
    ((by linarith [coarseStopsEntryTime hL] : entryS0 L / 32 ≤ entryS0 L / 2).trans ha) hb
  have hq (q : Point L) : ‖perpOp hL q‖ ≤ 2 := by
    have hp : ‖projOp hL q‖ = 1 := by simp [projOp, uVec_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [hp]
    linarith only [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H Shape)]
  have compressed (q : Point L) (B : H Shape →L[ℂ] H Shape) :
      ‖(perpOp hL q).comp (B.comp (perpOp hL q))‖ ≤ 4 * ‖B‖ := by
    calc
      _ ≤ ‖perpOp hL q‖ * (‖B‖ * ‖perpOp hL q‖) :=
        ((perpOp hL q).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (B.opNorm_comp_le _) (norm_nonneg _))
      _ ≤ 2 * (‖B‖ * 2) := by gcongr; exacts [hq q, hq q]
      _ = _ := by ring
  have rank_killed (q : Point L) (a : ℝ) :
      (perpOp hL q).comp ((blockOp hL q - a • projOp hL q).comp (perpOp hL q)) =
      (perpOp hL q).comp ((blockOp hL q).comp (perpOp hL q)) := by
    have hi : (projOp hL q).comp (projOp hL q) = projOp hL q := by
      simp [projOp, InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, uVec_norm]
    have hzero : (projOp hL q).comp (perpOp hL q) = 0 := by
      rw [perpOp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hi, sub_self]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, hzero, smul_zero, sub_zero]
  have hbnd (k : Freq) :
      ‖blockOp hL (p.1,k) -
        (F22.psiAtFrequency L p.1 k ^ 2) • projOp hL (p.1,k)‖ ≤ 1 / 200 ∨
      ‖blockOp hL (p.1,k)‖ ≤ 1 / 200 := by
    by_cases hk : torusFreqNorm k * corrLength L p.1 ≤ 2 * entryJ L ^ (-(1 / 128 : ℝ))
    · left
      have h := hlow k hk
      unfold F22.operatorProfileError at h
      rw [norm_error hL (p.1,k), ← ofReal_norm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (h.trans (ENNReal.ofReal_le_ofReal hsmall))
    · right
      have h := hhigh k (by linarith only [lt_of_not_ge hk, Real.rpow_nonneg (entryJ_pos hL).le (-(1 / 128 : ℝ))])
      rw [norm_block hL (p.1,k), ← ofReal_norm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (h.trans (ENNReal.ofReal_le_ofReal hsmall))
  have cut (n : ℕ) (hn : 0 < n) : (1 / (n : ℝ≥0∞)) = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine ⟨lt_of_le_of_lt (b := ENNReal.ofReal (1 / 50)) (iSup_le fun k => ?_) (by
    rw [show (16 : ℝ≥0∞) = (↑(16 : ℕ) : ℝ≥0∞) from rfl, cut _ (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num),
    lt_of_le_of_lt (b := ENNReal.ofReal (3 / 500)) (iSup_le fun k => iSup_le fun hk => ?_) (by
    rw [show (100 : ℝ≥0∞) = (↑(100 : ℕ) : ℝ≥0∞) from rfl, cut _ (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num)⟩
  · rw [norm_both hL (p.1,k), ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases hbnd k with ha | ha
    · rw [← rank_killed (p.1,k) (F22.psiAtFrequency L p.1 k ^ 2)]
      exact (compressed _ _).trans (by linarith)
    · exact (compressed _ _).trans (by linarith)
  · rw [norm_block hL (p.1,k), ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases hbnd k with ha | ha
    · let a := F22.psiAtFrequency L p.1 k ^ 2
      have hn : ‖a • projOp hL (p.1,k)‖ ≤ a := by
        exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by
          simp [a, projOp, uVec_norm, Real.norm_of_nonneg (sq_nonneg _)])
      have he := norm_le_norm_sub_add (blockOp hL (p.1,k)) (a • projOp hL (p.1,k))
      have hψ := profile_le (p.1,k) hR hk
      linarith only [he, hn, ha, hcut, hψ]
    · linarith

end

end Auxiliary386

open Auxiliary386
open Auxiliary77 (Shape)

set_option linter.unusedVariables false in
/-- The moving high-frequency supremum is used from time s₀/2 onward, where the frequency set is
nonempty for large L. -/
theorem continuity_and_nonattainment_of_coarse_stops_of_inputs
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
      (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  open Classical in
  let quantities (L : ℕ) :=
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    (ratio, pstop, fstop)
  (∀ L : ℕ, 1 ≤ L →
    let z := quantities L
    let subcritical := {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L}
    ContinuousOn z.1 subcritical ∧ ContinuousOn z.2.1 subcritical) ∧
  ∃ L₀ : ℕ, ∀ L ≥ L₀,
    let z := quantities L
    ContinuousOn z.2.2 {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L ∧
      entryS0 L / 2 ≤ flowTime L b} ∧
    ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    |z.1 β - 1| < τ ∧ z.2.1 β < 1 / 16 ∧ z.2.2 β < 1 / 100 := by
  classical
  have hχ (L : ℕ) (hL : 1 ≤ L) (B : ℝ≥0) (hB : (B : ℝ≥0∞) < criticalIntensity L) :
      susceptibility L B ≠ ⊤ := by
    obtain ⟨_, _, C, hC⟩ := (h_subcritical_uniform_integrability L hL B hB).1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC B le_rfl).1
  dsimp only
  constructor
  · intro L hL
    refine ⟨ratio_continuous hL (hχ L hL), continuousOn_iff_continuous_domRestrict.mpr ?_⟩
    let f (p : Point L) := ‖(perpOp hL p).comp ((blockOp hL p).comp (perpOp hL p))‖ₑ
    have hu := uVec_continuous hL (hχ L hL)
    have hP : Continuous (projOp hL) :=
      (((ContinuousLinearMap.smulRightL ℂ (H Shape) (H Shape)).continuous.comp
        ((innerSL ℂ).continuous.comp hu))).clm_apply hu
    have hQ : Continuous (perpOp hL) := continuous_const.sub hP
    have hf : Continuous f := (hQ.clm_comp ((block_continuous hL (hχ L hL)).clm_comp hQ)).eNorm
    have ht := continuous_maximum (D := (univ : Set (Point L))) isClosed_univ hf
      (fun _ => ⟨0, mem_univ _⟩)
      (fun b k a _ ha => ((hf.comp (continuous_id.prodMk continuous_const)).continuousAt
        (x := b)).eventually (lt_mem_nhds ha) |>.mono fun _ h => ⟨k, mem_univ _, h⟩)
    change Continuous (fun b : PosSub L => ⨆ k, F22.clusterOperatorNorm L b k
      (fun v => perp (b,k) (block L b (perp (b,k) v))))
    refine ht.congr fun b => ?_
    simp only [mem_univ, iSup_pos, f, ← norm_both hL]
  · obtain ⟨L₀, hlarge⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℕ)).and
      ((eventually_margin R₀ hR₀).and ((eventually_entry_error Cop (1 / 288) (1 / 200)
        (by norm_num) (by norm_num)).and (eventually_entry_error Cprofile (1 / 4000000) τ
          (by norm_num) hτ))))
    refine ⟨L₀, fun L hL => ?_⟩
    obtain ⟨hL₁, hm, hop, hsq⟩ := hlarge L hL
    constructor
    · apply continuousOn_iff_continuous_domRestrict.mpr
      let S : Set (PosSub L) := {b | entryS0 L / 2 ≤ flowTime L b.val}
      have ht := continuous_tail R₀ hR₀ (hχ L hL₁) (S := S)
        (fun b hb => hm b.val b.property.2 hb)
        (block_continuous hL₁ (hχ L hL₁)).eNorm
      let e (b : {b : ℝ≥0 // 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L ∧
          entryS0 L / 2 ≤ flowTime L b}) : S := ⟨⟨b.val,b.property.1,b.property.2.1⟩, b.property.2.2⟩
      have he : Continuous e := (continuous_subtype_val.subtype_mk _).subtype_mk _
      convert ht.comp he using 1
      funext b
      simp only [Set.domRestrict_apply, Function.comp_apply, e, ← norm_block hL₁]
    · intro T _ hprofile hc β hβ ht₁ ht₂
      let b : PosSub L := ⟨β, time_positive hL₁ ht₁, hβ⟩
      exact ⟨(hc β hβ ht₁ ht₂).2.2.2.1.trans_lt hsq,
        entry_operators hL₁ (b,0) hR₀ hcut hop.le hprofile ht₁ ht₂⟩

end Z6
