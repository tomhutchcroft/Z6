module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Defs.Sec6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Proofs.TripleContactPairMoments
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Evolution.AlternatingClusterKernelAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import Z6.Assembly.PhiBounds

/-! # Rephasing the capped exposure sum -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2984.TwoFrequencyMarkedCycleProfile

private theorem scaled_weight (L : ℕ) (β : ℝ≥0) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {m : ℕ} (r i : Fin (2*m)) (A : Tuple m) :
    (∏ j : Fin (2*m), if (ContactGraph.cycle m).odd j then
      ENNReal.ofReal (normalizedVolume L β (A j) ^ markVector [r,i] (Auxiliary170.odd (Auxiliary170.half j)))
      else ENNReal.ofReal (normalizedVolume L β (A j) ^ markVector [r,i] (Auxiliary170.even (Auxiliary170.half j)))) =
    ((A r).card * (A i).card : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β ^ 2) := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hrow (j : Fin (2*m)) :
      (if (ContactGraph.cycle m).odd j then
        ENNReal.ofReal (normalizedVolume L β (A j) ^ markVector [r,i] (Auxiliary170.odd (Auxiliary170.half j)))
        else ENNReal.ofReal (normalizedVolume L β (A j) ^ markVector [r,i] (Auxiliary170.even (Auxiliary170.half j)))) =
      ENNReal.ofReal (normalizedVolume L β (A j)) ^ markVector [r,i] j := by
    have hj := recover_position j
    have hZ : 0 ≤ normalizedVolume L β (A j) := div_nonneg ENNReal.toReal_nonneg hz.le
    split_ifs with hh <;> simp only [hh, ite_true, ite_false, Bool.false_eq_true] at hj <;>
      simp [hj, ENNReal.ofReal_pow hZ]
  simp only [hrow, marks_product]
  have hZ (j : Fin (2*m)) : ENNReal.ofReal (normalizedVolume L β (A j)) =
      (A j).card / ENNReal.ofReal (zetaReal L β) := by
    simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_natCast]
  rw [hZ, hZ, ENNReal.ofReal_pow hz.le]
  simp only [div_eq_mul_inv]
  rw [ENNReal.inv_pow]
  simp only [pow_two]
  ac_rfl

private noncomputable def massWeight {m : ℕ} (L : ℕ) (β : ℝ≥0) (r : Fin (2*m))
    (t : Fin m → ℕ → ℝ≥0) (fe fo : Fin m → Finset Site → ℝ≥0∞) (A : Tuple m) :=
  testedAtom L β r t A *
    (∏ j, if (ContactGraph.cycle m).odd j then fo (Auxiliary170.half j) (A j) else fe (Auxiliary170.half j) (A j)) /
      ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))

private noncomputable def wtPhase {m : ℕ} (r i : Fin (2*m)) (k : UnitAddTorus (Fin 6)) (w : Tuple m → ℝ≥0∞) :=
  ∑' A, ((w A).toReal : ℂ) * (conj (fourierMark k (A r)) * fourierMark k (A i))

private noncomputable def fullAt (L : ℕ) (β : ℝ≥0) {m : ℕ}
    (e : Fin m → ℕ) (j : Fin m) (A : Finset Site) :=
  ENNReal.ofReal (normalizedVolume L β A ^ e j)

private theorem full_weight {m : ℕ} (L : ℕ) (β : ℝ≥0) (r i : Fin (2*m))
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (t : Fin m → ℕ → ℝ≥0) (A : Tuple m) :
    massWeight L β r t (fullAt L β (fun j => markVector [r,i] (Auxiliary170.even j)))
      (fullAt L β (fun j => markVector [r,i] (Auxiliary170.odd j))) A =
      testedAtom L β r t A * ((A r).card * (A i).card : ℝ≥0∞) / ENNReal.ofReal (cycleUnitU L β (2*m)) := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  let U := exposureUnit L β (ContactGraph.cycle m) (fun _ => 0)
  have H : zetaReal L β ^ 2 * U = cycleUnitU L β (2*m) := by
    change _ * (cycleUnitU L β (2*m) * _) = _
    simp [ContactGraph.cycle]
    field_simp
  unfold massWeight fullAt
  erw [scaled_weight L β hb r i A]
  change _ * (_ / ENNReal.ofReal (zetaReal L β ^ 2)) / ENNReal.ofReal U = _
  simp only [div_eq_mul_inv,mul_assoc]
  rw [← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (sq_nonneg _), H]

private theorem phase_as_mass {m : ℕ} (L : ℕ) (β : ℝ≥0) (r i : Fin (2*m)) (h : r ≠ i)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hU : 0 < cycleUnitU L β (2*m))
    (t : Fin m → ℕ → ℝ≥0) (k : UnitAddTorus (Fin 6))
    (hw : (∑' A : Tuple m, testedAtom L β r t A * ((A r).card * (A i).card : ℝ≥0∞)) ≠ ⊤) :
    let full := fun (j : Fin (2*m)) (A : Finset Site) =>
      ENNReal.ofReal (normalizedVolume L β A ^ markVector [r,i] j)
    phasedSum L β r i k t = wtPhase r i k
      (massWeight L β r t (fun j => full (Auxiliary170.even j)) (fun j => full (Auxiliary170.odd j))) := by
  intro full
  rw [phased_sum_eq L β r i h k t hw]
  unfold wtPhase
  rw [← tsum_div_const]
  refine tsum_congr fun A => ?_
  erw [full_weight L β r i hb, mark_unit]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hU.le,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

private theorem total_weight {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (fe fo : Fin m → Finset Site → ℝ≥0∞) :
    (∑' A, massWeight L β 0 t fe fo A) = exposureSum L β (ContactGraph.cycle m) (0 : Fin (2*m))
      (fun ω A => ∀ j, if (ContactGraph.cycle m).odd j then (A j : Set Site) ∈
        clustersOff ((ContactGraph.cycle m).evenNeighbourUnion A j) (ω (some j))
        else (A j : Set Site) ∈ clusters (ω (some j)))
      (fun ω A j => if (ContactGraph.cycle m).odd j then
        closeAt ((ContactGraph.cycle m).evenNeighbourUnion A j) (ω (some j)) else ω (some j))
      (fun _ => 0) (fun η A ℓ _ => ∏ j, if (ContactGraph.cycle m).odd j then
        fo (Auxiliary170.half j) (A j) * (t (Auxiliary170.half j) (pivotalDist (η j)
          (ℓ ((finRotate (2*m)).symm j)).2 (ℓ j).1) : ℝ≥0∞) else fe (Auxiliary170.half j) (A j)) /
      ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0)) := by
  simp only [massWeight, div_eq_mul_inv, ENNReal.tsum_mul_right]
  let f (j : Fin (2*m)) (A : Finset Site) := if (ContactGraph.cycle m).odd j then fo (Auxiliary170.half j) A else fe (Auxiliary170.half j) A
  apply congrArg (· * _)
  refine (raw_density L β t f).symm.trans ?_
  unfold Auxiliary170.raw
  congr 1
  funext η B ℓ v
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only [Auxiliary170.rowTest,f]
  split_ifs <;> simp

private theorem total_full_weight {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) :
    ∑' A, massWeight L β 0 t (fullAt L β a) (fullAt L β b) A = Auxiliary170.volumeMass L β a b t := by
  simp only [massWeight, div_eq_mul_inv, ENNReal.tsum_mul_right, Auxiliary170.volumeMass]
  apply congrArg (· * _)
  refine Eq.trans ?_ (raw_density L β t (fun i => Auxiliary170.volumeMark L β (Auxiliary170.degrees a b i))).symm
  refine tsum_congr fun A => congrArg (testedAtom L β 0 t A * ·) (Finset.prod_congr rfl fun j _ => ?_)
  simp only [Auxiliary170.degrees, Auxiliary170.volumeMark, fullAt]
  split_ifs <;> rfl

private theorem massWeight_mono {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (fe fo ge go : Fin m → Finset Site → ℝ≥0∞)
    (he : ∀ j A, fe j A ≤ ge j A) (ho : ∀ j A, fo j A ≤ go j A) (A : Tuple m) :
    massWeight L β 0 t fe fo A ≤ massWeight L β 0 t ge go A := by
  apply ENNReal.div_le_div_right
  refine mul_le_mul_right (Finset.prod_le_prod fun j _ => ?_) _
  split_ifs <;> first | apply he | apply ho

private theorem wtPhase_sub_le {m : ℕ} (r i : Fin (2*m)) (k : UnitAddTorus (Fin 6))
    (u v : Tuple m → ℝ≥0∞) (hvu : ∀ A, v A ≤ u A) (hu : (∑' A, u A) ≠ ⊤) :
    ‖wtPhase r i k u - wtPhase r i k v‖ ≤ ((∑' A, u A) - ∑' A, v A).toReal := by
  let phase (A : Tuple m) := conj (fourierMark k (A r)) * fourierMark k (A i)
  have hp A : ‖phase A‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le ..)).trans
      (Auxiliary265.norm_fourierMark_le ..)
  have hs (f : Tuple m → ℝ≥0∞) (hf : (∑' A, f A) ≠ ⊤) :
      Summable (fun A => (f A).toReal * ‖phase A‖) :=
    (ENNReal.summable_toReal hf).of_nonneg_of_le (fun _ => by positivity)
      (fun A => mul_le_of_le_one_right ENNReal.toReal_nonneg (hp A))
  have hv := ne_top_of_le_ne_top hu (tsum_le_tsum hvu)
  have hA A := ne_top_of_le_ne_top hu (le_tsum u A)
  have hs' (f : Tuple m → ℝ≥0∞) (hf : (∑' A, f A) ≠ ⊤) :
      Summable (fun A => ((f A).toReal : ℂ) * phase A) :=
    .of_norm (by
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hs f hf)
  rw [wtPhase, wtPhase, ← (hs' u hu).tsum_sub (hs' v hv)]
  have hsub A : ((u A).toReal : ℂ) * phase A - ((v A).toReal : ℂ) * phase A =
      (((u A - v A).toReal : ℝ) : ℂ) * phase A := by
    rw [← sub_mul, ← Complex.ofReal_sub, ENNReal.toReal_sub_of_le (hvu A) (hA A)]
  simp_rw [hsub]
  have hf : (∑' A, (u A - v A)) ≠ ⊤ := ne_top_of_le_ne_top hu (tsum_le_tsum fun _ => tsub_le_self)
  refine (norm_tsum_le_tsum_norm ((hs' _ hf).norm)).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hdecomp : (∑' A, (u A - v A)) + (∑' A, v A) = ∑' A, u A := by
    rw [← tsum_add]; exact tsum_congr fun A => tsub_add_cancel_of_le (hvu A)
  rw [← hdecomp, ENNReal.add_sub_cancel_right hv, ENNReal.tsum_toReal_eq
    (fun A => ne_top_of_le_ne_top hf (le_tsum _ A))]
  exact (hs _ hf).tsum_le_tsum (fun A => mul_le_of_le_one_right ENNReal.toReal_nonneg (hp A))
    (ENNReal.summable_toReal hf)

private theorem displaced_mass {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (W : (Fin m → Finset Site) → (Fin m → Finset Site) → ℝ≥0∞) :
    (∑' A : Tuple m, testedAtom L β 0 t A *
      W (fun j => A (Auxiliary170.even j)) (fun j => A (Auxiliary170.odd j))) =
    ∑' A : Fin m → PairShape, ∑' d : {d : Fin m → Site // ∑ j, d j = 0},
      let v := fun j => ∑ q ∈ Finset.Iio j, d.1 q
      (∏ j, Auxiliary170.rootWeight (A j).1 0 * rowFactor L β (A j).1.val (A j).2
        (d.1 j +ᵥ (A (j+1)).1.val) (t j)) *
        W (fun j => v j +ᵥ (A j).1.val) (fun j => v j +ᵥ (A j).2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [paired_mass, reroot_pairs]
  refine tsum_congr fun A => tsum_congr fun d => ?_
  let v := Auxiliary170.based ((Auxiliary170.incEquiv n).symm d)
  have hv (j) : v (j+1) - v j = d.1 j := congrFun (congrArg Subtype.val
    ((Auxiliary170.incEquiv n).apply_symm_apply d)) j
  have hpos (j) : (∑ q ∈ Finset.Iio j, d.1 q) = v j := by
    have h := arc_sum v j
    simp only [hv] at h
    simpa only [v,Auxiliary170.based,Fin.cons_zero,sub_zero] using h
  have hnext (j) : v (j+1) +ᵥ (A (j+1)).1.val = v j +ᵥ (d.1 j +ᵥ (A (j+1)).1.val) := by
    rw [← add_vadd, ← hv]; abel_nf
  change _ * ((∏ j, rowFactor L β (v j +ᵥ (A j).1.val) (Auxiliary93.translate (v j) (A j).2)
    (v (j+1) +ᵥ (A (j+1)).1.val) (t j)) * W _ (fun j => Auxiliary93.translate (v j) (A j).2)) = _
  simp only [Auxiliary93.translate_apply, Auxiliary170.image_eq_vadd, hnext, rowFactor_shift, Finset.prod_mul_distrib, mul_assoc, hpos]
  rfl

private abbrev Rows (m : ℕ) := (Fin m → Finset Site) × (Fin m → Finset Site)
private abbrev Closed (m : ℕ) := {d : Fin m → Site // ∑ j, d j = 0}
private abbrev location {m : ℕ} (d : Fin m → Site) (j : Fin m) := ∑ q ∈ Finset.Iio j, d q
private def rowSite {m : ℕ} (i : Fin (2*m)) (b : Rows m) :=
  if (ContactGraph.cycle m).odd i then b.2 (Auxiliary170.half i) else b.1 (Auxiliary170.half i)
private noncomputable def rowPhase {m : ℕ} [NeZero m] (i : Fin (2*m)) (k : UnitAddTorus (Fin 6)) (b : Rows m) :=
  conj (fourierMark k (b.1 0)) * fourierMark k (rowSite i b)
private noncomputable def rawCoeff {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (A : Fin m → PairShape) (j : Fin m) (z : Site) :=
  (Auxiliary170.rootWeight (A j).1 0 * rowFactor L β (A j).1.val (A j).2 (z +ᵥ (A (j+1)).1.val) (t j)) *
    (fe j (A j).1.val * fo j (A j).2)

private theorem rephased_sum {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (i : Fin (2*m))
    (k : UnitAddTorus (Fin 6)) (t : Fin m → ℕ → ℝ≥0) (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (he : ∀ j A (z : Site), fe j (z +ᵥ A) = fe j A) (ho : ∀ j A (z : Site), fo j (z +ᵥ A) = fo j A)
    (hf : (∑' A, massWeight L β 0 t fe fo A) ≠ ⊤) :
    wtPhase 0 i k (massWeight L β 0 t fe fo) =
    ∑' x : (Fin m → PairShape) × Closed m,
      (((∏ j, rawCoeff L β t fe fo x.1 j (x.2.1 j)) /
        ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))).toReal : ℂ) *
      (rowPhase i k (fun j => (x.1 j).1.val, fun j => (x.1 j).2) * mFourier (location x.2.1 (Auxiliary170.half i)) k) := by
  classical
  let u (A : Tuple m) : Rows m := (fun j => A (Auxiliary170.even j), fun j => A (Auxiliary170.odd j))
  let v (x : (Fin m → PairShape) × Closed m) : Rows m := (fun j => location x.2.1 j +ᵥ (x.1 j).1.val,
    fun j => location x.2.1 j +ᵥ (x.1 j).2)
  let b (x : (Fin m → PairShape) × Closed m) := ∏ j, Auxiliary170.rootWeight (x.1 j).1 0 *
    rowFactor L β (x.1 j).1.val (x.1 j).2 (x.2.1 j +ᵥ (x.1 (j+1)).1.val) (t j)
  let U := ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
  let W (z : Rows m) := (∏ j, fe j (z.1 j) * fo j (z.2 j)) / U
  have hpush (T : Rows m → ℝ≥0∞) : (∑' A, testedAtom L β 0 t A * T (u A)) =
      ∑' x, b x * T (v x) := (displaced_mass L β t (fun b o => T (b,o))).trans (tsum_prod' (f := fun x => b x * T (v x))).symm
  have hhalf (j : Fin m) : Auxiliary170.half (Auxiliary170.odd j) = j := by apply Fin.ext; dsimp [Auxiliary170.half,Auxiliary170.odd]; omega
  have hwt (A : Tuple m) : massWeight L β 0 t fe fo A = testedAtom L β 0 t A * W (u A) := by
    let f (s : Fin (2*m)) := if (ContactGraph.cycle m).odd s then fo (Auxiliary170.half s) (A s) else fe (Auxiliary170.half s) (A s)
    change (testedAtom L β 0 t A * ∏ s, f s) / U = testedAtom L β 0 t A * ((∏ j, fe j (A (Auxiliary170.even j)) * fo j (A (Auxiliary170.odd j))) / U)
    rw [Auxiliary170.prod_pairs f,mul_div_assoc]
    apply congrArg (testedAtom L β 0 t A * ·)
    apply congrArg (· / U)
    refine Finset.prod_congr rfl fun j _ => ?_
    have hhe : Auxiliary170.half (Auxiliary170.even j) = j := by apply Fin.ext; simp [Auxiliary170.even,Auxiliary170.half]
    simp only [f,hhe,hhalf]
    simp [ContactGraph.cycle,Auxiliary170.even,Auxiliary170.odd]
  have hpick (A) : rowSite i (u A) = A i := by
    have hh := recover_position i
    dsimp only [rowSite,u]
    split_ifs at hh ⊢ <;> exact congrArg A hh
  have hphi (z : Rows m) : ‖rowPhase i k z‖ ≤ 1 := by
    rw [rowPhase,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le ..)).trans (Auxiliary265.norm_fourierMark_le ..)
  have hx (z : Site) (B : Finset Site) : fourierMark k (z +ᵥ B : Finset Site) = mFourier z k * fourierMark k B := by
    have he : z +ᵥ (B : Set Site) = ((z +ᵥ B : Finset Site) : Set Site) := by ext a; simp [Set.mem_vadd_set]
    rw [← he]
    exact Auxiliary265.isCovariant_fourierMark k B B.finite_toSet z
  let F := rowPhase i k
  have hmain := signed_push _ _ u v hpush W F ((tsum_congr hwt).symm ▸ hf) hphi
  refine Eq.trans (tsum_congr fun A => ?_) (hmain.trans (tsum_congr fun x => ?_))
  · dsimp only [F,rowPhase,u]
    erw [hwt,hpick]
    rfl
  · have hzero : Finset.Iio (0 : Fin m) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun j hj => Nat.not_lt_zero j.val (show j < (0 : Fin m) from Finset.mem_Iio.mp hj)
    have hsite : rowSite i (v x) = location x.2.1 (Auxiliary170.half i) +ᵥ
        rowSite i (fun j => (x.1 j).1.val, fun j => (x.1 j).2) := by
      dsimp only [rowSite,v]; split_ifs <;> rfl
    have hvw : b x * W (v x) = (∏ j, rawCoeff L β t fe fo x.1 j (x.2.1 j)) / U := by
      simp only [W,v,he,ho,rawCoeff,Finset.prod_mul_distrib,b,← mul_div_assoc]
    have hz : location x.2.1 0 = 0 := by simp [location,hzero]
    rw [hvw]
    apply congrArg (_ * ·)
    change conj (fourierMark k (location x.2.1 0 +ᵥ (x.1 0).1.val : Finset Site)) * fourierMark k (rowSite i (v x)) = _
    rw [hz,zero_vadd,hsite,hx]
    unfold rowPhase
    ring

private noncomputable def coefficient {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (A : Fin m → PairShape) (j : Fin m) (z : Site) :=
  (if 0 ∈ (A j).1.val then rowFactor L β (A j).1.val (A j).2 (z +ᵥ (A (j+1)).1.val) (t j) *
    (fe j (A j).1.val * fo j (A j).2) else 0) / (A (j+1)).1.val.card / ENNReal.ofReal ((flowG L β * chiReal L β)^2)

private theorem scale_product {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (t : Fin m → ℕ → ℝ≥0) (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (A : Fin m → PairShape) (d : Fin m → Site) : (∏ j, rawCoeff L β t fe fo A j (d j)) =
      (∏ j, coefficient L β t fe fo A j (d j)) * ENNReal.ofReal ((flowG L β * chiReal L β)^2)^m := by
  let D := ENNReal.ofReal ((flowG L β * chiReal L β)^2)
  have hd : D ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos (Auxiliary243.flowG_pos hL hb)
    (chiReal_pos (by simpa using hb))))).ne'
  let B j := rowFactor L β (A j).1.val (A j).2 (d j +ᵥ (A (j+1)).1.val) (t j) * (fe j (A j).1.val * fo j (A j).2)
  have hr j : rawCoeff L β t fe fo A j (d j) = (if 0 ∈ (A j).1.val then B j else 0) / (A j).1.val.card := by
    unfold rawCoeff Auxiliary170.rootWeight; split_ifs <;> simp [B,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]
  simp only [hr,coefficient,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show (∏ j, ((A (j+1)).1.val.card : ℝ≥0∞)⁻¹) = ∏ j, ((A j).1.val.card : ℝ≥0∞)⁻¹ from
    Equiv.prod_comp (Equiv.addRight (1 : Fin m)) (fun j => ((A j).1.val.card : ℝ≥0∞)⁻¹)]
  change _ = (_ * _) * D⁻¹^m * D^m
  rw [mul_assoc,← mul_pow,ENNReal.inv_mul_cancel hd ENNReal.ofReal_ne_top,one_pow,mul_one]

private theorem open_q {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (ht : ∀ j n, t j n ≤ 1) (hs : ∀ j A C, Summable (Auxiliary170.term L β 0 (b j) (t j) A C))
    (hw : Summable (Auxiliary170.word L β a b t 0)) :
    let q := fun (A : Fin m → Auxiliary170.Shape) j z => Auxiliary170.q L β (a j) (b j) (t j) (A j) (A (j+1)) z
    (∀ A j, (∑' z, q A j z) ≠ ⊤) ∧
      (∑' x : (Fin m → Auxiliary170.Shape) × (Fin m → Site), ∏ j, q x.1 j (x.2 j)) ≠ ⊤ := by
  intro q
  let c A j z := (q A j z).toNNReal
  have hq A j z : (c A j z : ℝ≥0∞) = q A j z := ENNReal.coe_toNNReal (Auxiliary170.q_finite hL hb _ _ _ (ht j) _ _ _)
  have hc A j z : (c A j z : ℂ) * mFourier z (0 : UnitAddTorus (Fin 6)) =
      ((Auxiliary170.prob L β (A j)).toReal : ℂ) * (normalizedVolume L β (A j).val : ℂ)^a j *
        Auxiliary170.term L β 0 (b j) (t j) (A j) (A (j+1)) z := Auxiliary170.coeff_term hL hb 0 _ _ _ (ht j) _ _ _
  have hs' A j : Summable (c A j) := by
    have h := (hs j (A j) (A (j+1))).mul_left
      (((Auxiliary170.prob L β (A j)).toReal : ℂ) * (normalizedVolume L β (A j).val : ℂ)^a j)
    simp_rw [← hc] at h
    exact NNReal.summable_coe.mp (Complex.summable_ofReal.mp (by simpa [mFourier] using h))
  have hword A : (∏ j, ∑' z, (c A j z : ℂ) * mFourier z (0 : UnitAddTorus (Fin 6))) =
      Auxiliary170.word L β a b t 0 A := by simp only [hc,tsum_mul_left,Auxiliary170.word,mul_assoc]
  have hzero A : ((∏ j, ∑' z, c A j z : ℝ≥0) : ℂ) = Auxiliary170.word L β a b t 0 A := by
    simpa only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, mul_one, ← Complex.ofReal_tsum, NNReal.coe_tsum, Complex.ofReal_prod,
      NNReal.coe_prod] using hword A
  have hs0 := NNReal.summable_coe.mp (Complex.summable_ofReal.mp (hw.congr fun A => (hzero A).symm))
  have hrow A j : (∑' z, q A j z) = ↑(∑' z, c A j z) := by
    simp_rw [← hq]; exact ENNReal.tsum_coe_eq (hs' A j).hasSum
  refine ⟨fun A j => (hrow A j) ▸ ENNReal.coe_ne_top, ?_⟩
  rw [tsum_prod']
  have hprod A := Auxiliary170.prod_tsum_weights (fun j z => q A j z)
  simp only [hprod,hrow,← ENNReal.ofNNReal_finsetProd]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hs0

private theorem row_total {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0}
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (A : Fin m → Auxiliary170.Shape) (j : Fin m) (z : Site) :
    (∑' E : Finset Site, coefficient L β t (fullAt L β a) (fullAt L β b)
      (fun k => (A k,E)) j z) =
    Auxiliary170.q L β (a j) (b j) (t j) (A j) (A (j+1)) z := by
  by_cases h : 0 ∈ (A j).val
  · simp only [coefficient,Auxiliary170.q,h,ite_true,div_eq_mul_inv,ENNReal.tsum_mul_right]
    congr 2
    simp only [rowFactor,fullAt,Auxiliary170.volumeMark,Auxiliary170.Kpos]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun E => by ac_rfl
  · simp [coefficient,Auxiliary170.q,h]

private theorem open_mass {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0} (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (he : ∀ j A, fe j A ≤ fullAt L β a j A)
    (ho : ∀ j A, fo j A ≤ fullAt L β b j A)
    (hq : (∑' x : (Fin m → Auxiliary170.Shape) × (Fin m → Site),
      ∏ j, Auxiliary170.q L β (a j) (b j) (t j) (x.1 j) (x.1 (j+1)) (x.2 j)) ≠ ⊤) :
    (∑' x : (Fin m → PairShape) × (Fin m → Site), ∏ j, coefficient L β t fe fo x.1 j (x.2 j)) ≠ ⊤ := by
  let c := coefficient L β t (fullAt L β a) (fullAt L β b)
  have hle (A j z) : coefficient L β t fe fo A j z ≤ c A j z := by
    dsimp only [c,coefficient]
    split_ifs <;> first | rfl | exact ENNReal.div_le_div_right (ENNReal.div_le_div_right (mul_le_mul_right (mul_le_mul' (he ..) (ho ..)) _) _) _
  apply ne_top_of_le_ne_top _ (tsum_le_tsum fun x => Finset.prod_le_prod fun j _ => hle x.1 j (x.2 j))
  let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Auxiliary170.Shape) (fun _ => Finset Site)
  rw [tsum_prod', e.symm.tsum_eq (fun A => ∑' d : Fin m → Site, ∏ j, c A j (d j)) |>.symm,tsum_prod']
  rw [tsum_prod'] at hq
  have h (A : Fin m → Auxiliary170.Shape) (d : Fin m → Site) : (∑' E : Fin m → Finset Site, ∏ j, c (fun k => (A k,E k)) j (d j)) =
      (∏ j, Auxiliary170.q L β (a j) (b j) (t j) (A j) (A (j+1)) (d j)) := by
    change (∑' E : Fin m → Finset Site, ∏ j, c (fun k => (A k,E j)) j (d j)) = _
    rw [Auxiliary170.prod_tsum_weights (fun j E => c (fun k => (A k,E)) j (d j))]
    simp only [c, row_total]
  change (∑' A : Fin m → Auxiliary170.Shape, ∑' E : Fin m → Finset Site, ∑' d : Fin m → Site,
    ∏ j, c (fun k => (A k,E k)) j (d j)) ≠ ⊤
  have hr (A : Fin m → Auxiliary170.Shape) := tsum_comm (f := fun (E : Fin m → Finset Site) (d : Fin m → Site) =>
    ∏ j, c (fun k => (A k,E k)) j (d j))
  simp_rw [hr]
  simpa only [h] using hq

private noncomputable def rowLabel {m : ℕ} [NeZero m] (i : Fin (2*m)) (k : UnitAddTorus (Fin 6))
    (j : Fin m) (A E : Finset Site) :=
  (if j = 0 then conj (fourierMark k A) else 1) *
    (if j = Auxiliary170.half i then fourierMark k (if (ContactGraph.cycle m).odd i then E else A) else 1)

private theorem label_product {m : ℕ} [NeZero m] (i : Fin (2*m)) (k : UnitAddTorus (Fin 6)) (B : Rows m) :
    (∏ j, rowLabel i k j (B.1 j) (B.2 j)) = rowPhase i k B := by
  simp only [rowLabel,Finset.prod_mul_distrib,rowPhase,rowSite]
  cases (ContactGraph.cycle m).odd i <;> simp

open Auxiliary2974.WideBallTraceWordExpansion (wt terms Bdd Kernel)
open Auxiliary2986.LeadingMarkedTraceWord (shift_prod Bounded pair_sum point_sum group_edges)
open Auxiliary1208 (Shape)
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}

private theorem regroup_mixed {X : Type} (J : Finset (Fin m)) (hj : ∀ i ∈ J, i+1 ∉ J)
    (w : X → ℂ) (u v : Fin m → X → ℂ) (M : Fin m → X → ℂ) (K : Fin m → X → X → ℂ)
    (c : Fin m → ℂ) (hm : ∀ i ∈ J, ∀ x, M i x = 1 ∧ M (i+1) x = 1) (A : Fin m → X) :
    (∏ i, w (A i) * (M i (A i) * (if i ∈ J then K i (A i) (A (i+1))
        else c i * u i (A i) * conj (v (i+1) (A (i+1)))))) =
      ∏ i, if i ∈ J then w (A i) * conj (v i (A i)) * (w (A (i+1)) * K i (A i) (A (i+1)) * u (i+1) (A (i+1)))
        else if i-1 ∈ J then c i else (w (A i) * conj (v i (A i)) * M i (A i) * u i (A i)) * c i := by
  let l i := w (A i) * M i (A i) * (if i ∈ J then K i (A i) (A (i+1)) else c i * u i (A i))
  let r i := if i-1 ∈ J then 1 else conj (v i (A i))
  let a i := if i ∈ J then w (A i) * conj (v i (A i)) * K i (A i) (A (i+1))
    else if i-1 ∈ J then c i else w (A i) * conj (v i (A i)) * M i (A i) * u i (A i) * c i
  let b i := if i-1 ∈ J then w (A i) * u i (A i) else 1
  calc
    _ = ∏ i, l i * r (i+1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [l,r,add_sub_cancel_right]; split_ifs <;> ring
    _ = ∏ i, a i * b (i+1) := by
      conv_lhs => rw [Finset.prod_mul_distrib, shift_prod r, ← Finset.prod_mul_distrib]
      conv_rhs => rw [Finset.prod_mul_distrib, shift_prod b, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hp : i-1 ∈ J
      · have hi : i ∉ J := by simpa using hj _ hp
        have he : M i (A i) = 1 := by simpa using (hm _ hp (A i)).2
        simp [l,r,a,b,hp,hi,he]; ring
      by_cases hi : i ∈ J
      · simp [l,r,a,b,hp,hi,(hm _ hi (A i)).1]; ring
      simp [l,r,a,b,hp,hi]; ring
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [a,b,add_sub_cancel_right]; split_ifs <;> ring

private noncomputable abbrev diagPair (L : ℕ) (β : ℝ≥0) (v M u : Shape → ℂ) :=
  ∑' A, (wt L β A : ℂ) * conj (v A) * M A * u A

private theorem diagPair_sum (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {v M u : Shape → ℂ} (hv : Bounded v) (hM : Bounded M) (hu : Bounded u) :
    Summable (fun A => (wt L β A : ℂ) * conj (v A) * M A * u A) := by
  obtain ⟨B,hB,hv⟩ := hv
  obtain ⟨R,hR,hM⟩ := hM
  obtain ⟨N,hN,hu⟩ := hu
  have hw (A) : 0 ≤ wt L β A := ENNReal.toReal_nonneg
  apply Summable.of_norm_bounded ((((Auxiliary2974.WideBallTraceWordExpansion.shapeWeight_sum hb).summable.mul_right B).mul_right R).mul_right N)
  intro A
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (hw _)]
  change _ ≤ wt L β A * B * R * N
  gcongr <;> first | exact hv _ | exact hM _ | exact hu _

private theorem factor_mixed (hb : (β : ℝ≥0∞) < criticalIntensity L) (J : Finset (Fin m))
    (hj : ∀ i ∈ J, i+1 ∉ J) (u v M : Fin m → Shape → ℂ) (K : Fin m → Kernel) (c : Fin m → ℂ)
    (hu : ∀ i, Bounded (u i)) (hv : ∀ i, Bounded (v i)) (hm : ∀ i, Bounded (M i))
    (hK : ∀ i ∈ J, Bdd (K i)) (hM : ∀ i ∈ J, ∀ x, M i x = 1 ∧ M (i+1) x = 1)
    (hpair : ∀ i ∈ J, u (i+1) = v i) :
    let H i A C := M i A * (if i ∈ J then K i A C else c i * u i A * conj (v (i+1) C))
    let part i := if i ∈ J then Auxiliary77.pairing (wt L β) (v i) (Auxiliary77.operate (wt L β) (K i) (v i))
      else (if i-1 ∈ J then 1 else diagPair L β (v i) (M i) (u i)) * c i
    (∑' A, terms L β H A) = ∏ i, part i := by
  intro H part
  let o : Shape := ⟨{0},by simp⟩
  let w (A) : ℂ := wt L β A
  let F (i : Fin m) (p : Shape × Shape) : ℂ :=
    if i ∈ J then w p.1 * conj (v i p.1) * (w p.2 * K i p.1 p.2 * u (i+1) p.2)
    else if i-1 ∈ J then (if p = (o,o) then c i else 0)
    else if p.2 = o then (w p.1 * conj (v i p.1) * M i p.1 * u i p.1) * c i else 0
  have hs i : HasSum (F i) (part i) := by
    by_cases hi : i ∈ J
    · simp only [F,part,hi,ite_true,hpair i hi]
      exact pair_sum hb (hK i hi) (hv i)
    by_cases hp : i-1 ∈ J
    · simp only [F,part,hi,hp,ite_false,ite_true,one_mul]
      exact hasSum_ite_eq (o,o) (c i)
    simp only [F,part,hi,hp,ite_false]
    have h := point_sum o _ ((diagPair_sum hb (hv i) (hm i) (hu i)).mul_right (c i))
    rw [tsum_mul_right] at h
    exact h
  have h₁ i p (h : F i p ≠ 0) (hp : i-1 ∈ J) : p.1 = o := by
    have hi : i ∉ J := by simpa using hj _ hp
    simp only [F,hi,hp,ite_false,ite_true] at h
    split at h
    · subst p; rfl
    contradiction
  have h₂ i p (h : F i p ≠ 0) (hi : i ∉ J) : p.2 = o := by
    by_contra hn
    have hne : p ≠ (o,o) := fun h => hn (congrArg Prod.snd h)
    simp [F,hi,hn,hne] at h
  have h := group_edges o J F (fun i => (hs i).summable) h₁ h₂
  simp only [(hs _).tsum_eq] at h
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro A
  refine (regroup_mixed J hj w u v M K c hM A).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J
  · have hn : i-1 ∉ J := fun hp => (show i ∉ J by simpa using hj _ hp) hi
    simp [F,hi,hn]
  simp only [F,hi,ite_false]
  by_cases hp : i-1 ∈ J <;> simp [hp]

end Auxiliary2984.TwoFrequencyMarkedCycleProfile
end Z6
