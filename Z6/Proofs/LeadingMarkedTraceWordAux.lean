module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.External.Russo
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux4
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.UnmarkedRunFrequencyIntegralAux
import Z6.Assembly.PhiBounds
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Isolated tested edges in the leading word -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2986.LeadingMarkedTraceWord

open Auxiliary2974.WideBallTraceWordExpansion Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary1208

variable {L m : ℕ} [NeZero m] {β : ℝ≥0}

/-- An isolated edge takes ownership of both its endpoints. The missing
coordinates in the product space are filled by a fixed dummy value. -/
private theorem group_edges {X : Type} (o : X) (J : Finset (Fin m))
    (F : Fin m → X × X → ℂ) (hs : ∀ i, Summable (F i))
    (h₁ : ∀ i p, F i p ≠ 0 → i-1 ∈ J → p.1 = o)
    (h₂ : ∀ i p, F i p ≠ 0 → i ∉ J → p.2 = o) :
    let E := fun (A : Fin m → X) i =>
      (if i-1 ∈ J then o else A i, if i ∈ J then A (i+1) else o)
    HasSum (fun A => ∏ i, F i (E A i)) (∏ i, ∑' p, F i p) := by
  intro E
  let D (B : Fin m → X × X) i := if i-1 ∈ J then (B (i-1)).2 else (B i).1
  have inj : Function.Injective E := by
    apply Function.LeftInverse.injective (g := D)
    intro A
    funext i
    simp only [D, E, sub_add_cancel]
    split_ifs <;> rfl
  let G (B : Fin m → X × X) := ∏ i, F i (B i)
  have hsupp : Function.support G ⊆ Set.range E := by
    intro B hB
    have h i := Finset.prod_ne_zero_iff.mp (show ∏ i, F i (B i) ≠ 0 from hB) i (Finset.mem_univ i)
    refine ⟨D B, ?_⟩
    funext i
    apply Prod.ext <;> simp only [E,D,add_sub_cancel_right]
    · split_ifs with hi
      · exact (h₁ i _ (h i) hi).symm
      rfl
    · split_ifs with hi
      · rfl
      exact (h₂ i _ (h i) hi).symm
  have h : HasSum G _ := Auxiliary170.hasSum_prod_coeff F hs
  rw [← h.tsum_eq, ← inj.tsum_eq hsupp]
  exact (h.summable.comp_injective inj).hasSum

private theorem shift_prod (f : Fin m → ℂ) :
    (∏ i, f (i+1)) = ∏ i, f i := Equiv.prod_comp (Equiv.addRight 1) f

private theorem regroup {X : Type} (J : Finset (Fin m)) (hj : ∀ i ∈ J, i+1 ∉ J)
    (w v : X → ℂ) (M : Fin m → X → ℂ) (K : Fin m → X → X → ℂ)
    (c : Fin m → ℂ) (hm : ∀ i ∈ J, ∀ x, M i x = 1 ∧ M (i+1) x = 1) (A : Fin m → X) :
    (∏ i, w (A i) * (M i (A i) * (if i ∈ J then K i (A i) (A (i+1))
        else c i * v (A i) * conj (v (A (i+1)))))) =
      ∏ i, if i ∈ J then w (A i) * conj (v (A i)) * (w (A (i+1)) * K i (A i) (A (i+1)) * v (A (i+1)))
        else if i-1 ∈ J then c i else (w (A i) * conj (v (A i)) * M i (A i) * v (A i)) * c i := by
  let l i := w (A i) * M i (A i) * (if i ∈ J then K i (A i) (A (i+1)) else c i * v (A i))
  let r i := if i-1 ∈ J then 1 else conj (v (A i))
  let a i := if i ∈ J then w (A i) * conj (v (A i)) * K i (A i) (A (i+1))
    else if i-1 ∈ J then c i else w (A i) * conj (v (A i)) * M i (A i) * v (A i) * c i
  let b i := if i-1 ∈ J then w (A i) * v (A i) else 1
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

private def Bounded (v : Shape → ℂ) := ∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N

private theorem pair_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) {K : Kernel} (hk : Bdd K)
    {v : Shape → ℂ} (hv : Bounded v) :
    HasSum (fun p : Shape × Shape => (wt L β p.1 : ℂ) * conj (v p.1) *
      ((wt L β p.2 : ℂ) * K p.1 p.2 * v p.2))
      (Auxiliary77.pairing (wt L β) v (Auxiliary77.operate (wt L β) K v)) := by
  obtain ⟨N,hN,hv⟩ := hv
  obtain ⟨R,hR,hk⟩ := hk
  let w := wt L β
  let F (p : Shape × Shape) := (w p.1 : ℂ) * conj (v p.1) * ((w p.2 : ℂ) * K p.1 p.2 * v p.2)
  have sw : Summable w := (shapeWeight_sum hb).summable
  have hw (x) : 0 ≤ w x := ENNReal.toReal_nonneg
  have hs : Summable F := by
    apply Summable.of_norm_bounded ((sw.mul_right N).mul_of_nonneg ((sw.mul_right R).mul_right N)
      (fun x => mul_nonneg (hw x) hN) (fun x => mul_nonneg (mul_nonneg (hw x) hR) hN))
    intro p
    simp only [F,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (hw _)]
    gcongr <;> first | exact hv _ | exact hk _ _
  suffices ∑' p, F p = Auxiliary77.pairing w v (Auxiliary77.operate w K v) from this ▸ hs.hasSum
  rw [hs.tsum_prod' fun x => hs.prod_factor x]
  simp only [F, Auxiliary77.pairing, Auxiliary77.operate, tsum_mul_left]

private theorem point_sum {X Y : Type} [DecidableEq Y] (o : Y) (f : X → ℂ) (hf : Summable f) :
    HasSum (fun p : X × Y => if p.2 = o then f p.1 else 0) (∑' x, f x) := by
  let e : X → X × Y := fun x => (x,o)
  have hi : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  rw [← hi.hasSum_iff]
  · simpa [Function.comp_def,e] using hf.hasSum
  · rintro ⟨x,y⟩ h
    by_cases he : y = o
    · exact (h ⟨x, by simp [e,he]⟩).elim
    simp [he]

noncomputable section

private abbrev vec (L : ℕ) (β : ℝ≥0) (θ : Freq) (x : Shape) := normalizedMark L β θ x.val
private abbrev Q (L : ℕ) (β : ℝ≥0) (v : Shape → ℂ) (x : Shape) :=
  if boundaryOverlapWeight L β x.val ≤ cutLevel L β then v x else 0
private abbrev diag (L : ℕ) (β : ℝ≥0) (v : Shape → ℂ) (k : ℕ) :=
  ∑' A : Shape, (wt L β A : ℂ) * conj (v A) * cm L β (radius L β) k A.1 * v A
private abbrev tester (L : ℕ) (β : ℝ≥0) (θ : Freq) (t : ℕ → ℝ≥0) :=
  act L β θ (radius L β) 0 t
private abbrev elem (L : ℕ) (β : ℝ≥0) (θ : Freq) (t : ℕ → ℝ≥0) (v : Shape → ℂ) :=
  Auxiliary77.pairing (wt L β) v (Auxiliary77.operate (wt L β) (tester L β θ t) v)
private abbrev piece (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) (v : Shape → ℂ) (i : Fin m) :=
  if i ∈ R.J then elem L β θ (R.t i) v else
    (if i-1 ∈ R.J then 1 else diag L β v (R.a i)) * R.co L β θ i
private abbrev kernels (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) (v : Shape → ℂ) (i : Fin m) : Kernel :=
  fun A C => cm L β (radius L β) (R.a i) A.val *
    (if i ∈ R.J then tester L β θ (R.t i) A C else R.co L β θ i * v A * conj (v C))

private theorem no_prev {R : Rows m} {i} (hi : i ∈ R.J) : i-1 ∉ R.J := by
  intro hp
  exact (R.sep _ hp).2.2.2 (by simpa using hi)

private theorem diag_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    {v : Shape → ℂ} (hv : Bounded v) (k : ℕ) :
    Summable (fun A => (wt L β A : ℂ) * conj (v A) * cm L β (radius L β) k A.1 * v A) := by
  obtain ⟨N, hn, hv⟩ := hv
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have hw (A) : 0 ≤ wt L β A := ENNReal.toReal_nonneg
  apply Summable.of_norm_bounded ((((shapeWeight_sum hb).summable.mul_right N).mul_right
    (radius L β ^ k)).mul_right N)
  intro A
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (hw _)]
  change _ ≤ wt L β A * N * radius L β ^ k * N
  gcongr <;> first | exact hv _ | exact cm_le hr k A

private theorem factorize (R : Rows m) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (θ : Freq) {v : Shape → ℂ} (hv : Bounded v) :
    HasSum (terms L β (kernels R L β θ v)) (∏ i, piece R L β θ v i) := by
  let o : Shape := ⟨{0},by simp⟩
  let w (A) : ℂ := wt L β A
  let M i (A : Shape) := cm L β (radius L β) (R.a i) A.1
  let K i := tester L β θ (R.t i)
  let c := R.co L β θ
  let F (i : Fin m) (p : Shape × Shape) : ℂ :=
    if i ∈ R.J then w p.1 * conj (v p.1) * (w p.2 * K i p.1 p.2 * v p.2)
    else if i-1 ∈ R.J then (if p = (o,o) then c i else 0)
    else if p.2 = o then (w p.1 * conj (v p.1) * M i p.1 * v p.1) * c i else 0
  have hs i : HasSum (F i) (piece R L β θ v i) := by
    by_cases hi : i ∈ R.J
    · simp only [F,piece,hi,ite_true]
      exact pair_sum hb (act_bdd hL hb θ (Real.rpow_nonneg hd.le _) 0 _ (R.ht i)) hv
    by_cases hp : i-1 ∈ R.J
    · simp only [F,piece,hi,hp,ite_false,ite_true,one_mul]
      exact hasSum_ite_eq (o,o) (c i)
    simp only [F,piece,hi,hp,ite_false]
    have h := point_sum o _ ((diag_sum hb hd hv (R.a i)).mul_right (c i))
    rw [tsum_mul_right] at h
    exact h
  have h₁ i p (h : F i p ≠ 0) (hp : i-1 ∈ R.J) : p.1 = o := by
    have hi : i ∉ R.J := fun hi => no_prev hi hp
    simp only [F,hi,hp,ite_false,ite_true] at h
    split at h
    · subst p; rfl
    contradiction
  have h₂ i p (h : F i p ≠ 0) (hi : i ∉ R.J) : p.2 = o := by
    by_contra hn
    have hne : p ≠ (o,o) := fun h => hn (congrArg Prod.snd h)
    simp [F,hi,hn,hne] at h
  have h := group_edges o R.J F (fun i => (hs i).summable) h₁ h₂
  simp only [(hs _).tsum_eq] at h
  have hm (i) (hi : i ∈ R.J) (A) : M i A = 1 ∧ M (i+1) A = 1 := by
    simp [M,(R.sep i hi).1,(R.sep i hi).2.1,cm]
  apply h.congr_fun
  intro A
  refine (regroup R.J (fun i hi => (R.sep i hi).2.2.2) w v M K c hm A).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R.J
  · simp [F,hi,no_prev hi]
  simp only [F,hi,ite_false]
  by_cases hp : i-1 ∈ R.J <;> simp [hp]

private theorem vec_bdd (L : ℕ) (β : ℝ≥0) (θ : Freq) : Bounded (vec L β θ) := by
  refine ⟨1 / Real.sqrt (phi L β θ), by positivity, fun A => ?_⟩
  rw [vec,normalizedMark,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (Auxiliary265.norm_fourierMark_le ..) (Real.sqrt_nonneg _)

private theorem vec_cov (L : ℕ) (β : ℝ≥0) (θ : Freq) : ShapeCovariant θ (vec L β θ) := by
  intro A z
  simp only [vec,shiftShape, Finset.coe_vadd_finset, mark_cov θ A.val A.val.finite_toSet z]

private theorem vec_size (hb : (β : ℝ≥0∞) < criticalIntensity L) {θ : Freq} (hp : 0 < phi L β θ) :
    squareSize (wt L β) (vec L β θ) = 1 := by
  simp only [squareSize,vec,real_prob hb,← sq_sum hb]
  exact Auxiliary265.nsq_normalizedMark hb θ hp

private theorem scalar_zero (hb : (β : ℝ≥0∞) < criticalIntensity L) {θ : Freq} (hp : 0 < phi L β θ) :
    scalar L β θ (radius L β) 0 = 1 := by
  have hv := vec_size hb hp
  have hs := squareSize_summable _ (fun _ => ENNReal.toReal_nonneg) _ (hv.trans_lt ENNReal.one_lt_top)
  rw [squareSize_real _ (fun _ => ENNReal.toReal_nonneg) _ hs] at hv
  have h := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))),
    ENNReal.toReal_one] at h
  simpa [Auxiliary77.pairing,scalar,cm,vec] using
    (Auxiliary77.pairing_self (wt L β) (vec L β θ)).trans (by rw [h,Complex.ofReal_one])

private def TestSeries (L : ℕ) (β : ℝ≥0) :=
  ∀ (θ : Freq) (t : ℕ → ℝ≥0), (∀ n, t n ≤ 1) →
    ∀ A C, Summable (Auxiliary170.term L β θ 0 t A C)

private theorem tester_sum (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : TestSeries L β) (θ : Freq) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (A C : Shape) :
    HasSum (fun z : Auxiliary1208.Site => mFourier z θ * markedContactKernel L β
        (fun η _ x y => (t (pivotalDist η x y) : ℂ)) A.1 (z +ᵥ C.1) /
        ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ))
      (tester L β θ t A C) := by
  have h : HasSum (Auxiliary170.term L β θ 0 t A C) (tester L β θ t A C) := by
    rw [tester,act,cappedBlock_eq hL hb _ _ _ ht]
    simpa only [true_or,ite_true,Auxiliary170.term] using (hs θ t ht A C).hasSum
  apply h.congr_fun
  intro z
  simp only [Auxiliary170.term,Auxiliary170.Kpos_kernel hL hb 0 t ht,tested_eq_kpos hL hb t ht]

private theorem elem_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : TestSeries L β) (hd : 0 < flowLambda L β) (θ : Freq) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) :
    elem L β θ t (vec L β θ) = clusterInner L β (normalizedMark L β θ)
      (markedBlock L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) (normalizedMark L β θ)) := by
  let u := normalizedMark L β θ
  let v := vec L β θ
  let K := tester L β θ t
  let g : ContactMultiplier := fun η _ x y => (t (pivotalDist η x y) : ℂ)
  let B := markedBlock L β g u
  let w := wt L β
  obtain ⟨M,hM,hK⟩ : Bdd K := act_bdd hL hb θ (Real.rpow_nonneg hd.le _) _ _ ht
  have hh := (mark_fin hb θ).trans_lt ENNReal.one_lt_top
  have he (A : Shape) : B A.1 = Auxiliary77.operate w K v A := by
    unfold B markedBlock
    rw [finLift_coe]
    let F : Mark := finLift fun C : Finset Auxiliary1208.Site =>
      (∑' z : Auxiliary1208.Site, markedContactKernel L β g A.1 (z +ᵥ C) *
        u ((z +ᵥ C : Finset Auxiliary1208.Site) : Set Auxiliary1208.Site)) /
        ((flowG L β ^ 2 * chiReal L β * A.1.card * C.card : ℝ) : ℂ)
    have hf (C : Shape) : F C.1 = K A C * v C := by
      conv_lhs => simp only [F,finLift_coe,← tsum_div_const]
      apply HasSum.tsum_eq
      apply ((tester_sum hL hb hs θ t ht A C).mul_right (v C)).congr_fun
      intro z
      rw [Finset.coe_vadd_finset,show u _ = _ from mark_cov θ C.1 C.1.finite_toSet z]
      dsimp only [v,vec,g]
      ring
    rw [complex_sum hb F]
    · exact tsum_congr fun C => by rw [hf]; exact (mul_assoc ..).symm
    simp_rw [hf,eNorm_mul]
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r:=M)) (mass_l1 hb hh))
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun C => ?_
    rw [mul_left_comm,← ofReal_norm (K A C)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hK A C)) _
  have hsq : squareSize w v < ⊤ := by
    simp only [squareSize,w,v,vec,real_prob hb,← sq_sum hb]
    exact hh
  have hw (x) : 0 ≤ w x := ENNReal.toReal_nonneg
  have hB : Auxiliary1208.sq L β B < ⊤ := by
    have h := (Auxiliary77.output_l2_bound hw (shapeWeight_sum hb) hK (squareSize_summable _ hw v hsq)).1
    have h' := (squareSize_real w hw _ h).trans_lt ENNReal.ofReal_lt_top
    rw [sq_sum hb]
    simp only [he]
    simpa only [squareSize,w,real_prob hb] using h'
  rw [inner_sum hb hh hB]
  exact tsum_congr fun A => by rw [show B A.1 = _ from he A]; exact mul_assoc ..

private theorem leading_eq (R : Rows m) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : TestSeries L β) (hd : 0 < flowLambda L β) {θ : Freq} (hp : 0 < phi L β θ) :
    (∏ i, piece R L β θ (vec L β θ) i) = R.leading L β θ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R.J
  · simp only [piece,hi,ite_true,elem_eq hL hb hs hd θ _ (R.ht i),(R.sep i hi).1,scalar_zero hb hp,one_mul]
  have he : (if i-1 ∈ R.J then 1 else diag L β (vec L β θ) (R.a i)) =
      scalar L β θ (radius L β) (R.a i) := by
    split_ifs with hp'
    · rw [show R.a i = 0 by simpa using (R.sep _ hp').2.1,scalar_zero hb hp]
    rfl
  simp only [piece,hi,ite_false,he,Rows.co,psi,Auxiliary727.psi_eq]

private theorem masked_terms (R : Rows m) (θ : Freq) (A : Fin m → Shape) :
    let u := vec L β θ
    let good (x : Shape) := boundaryOverlapWeight L β x.val ≤ cutLevel L β
    terms L β (fun i x y => if good x ∧ good y then kernels R L β θ u i x y else 0) A =
      terms L β (kernels R L β θ (Q L β u)) A := by
  intro u good
  by_cases hg : ∀ i, good (A i)
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hg i, hg (i+1), and_self, ite_true]
    simp only [Q,kernels,ite_eq_left (show boundaryOverlapWeight L β _ ≤ _ from hg i),
      ite_eq_left (show boundaryOverlapWeight L β _ ≤ _ from hg (i+1))]
  push Not at hg
  obtain ⟨i,hi⟩ := hg
  unfold terms
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
  symm
  by_cases hj : i ∈ R.J
  · apply Finset.prod_eq_zero (Finset.mem_univ (i-1))
    simp [kernels,no_prev hj,Q,show ¬ boundaryOverlapWeight L β (A i).val ≤ cutLevel L β from hi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [kernels,hj,Q,show ¬ boundaryOverlapWeight L β (A i).val ≤ cutLevel L β from hi]

end

noncomputable section

-- The rank-one estimate at zero controls the absolute values of every test.
private theorem test_op (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hp : F22.operatorProfileError L β 0 ≤ 1) (θ : Freq)
    (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) : Op L β θ (tester L β θ t) 2 := by
  have topmask (K : Kernel) : mask L β ⊤ (fun _ => 1) K = K := by
    funext x y; simp [mask,sandwich]
  let B := ordinaryBlock L β 0
  let R := rk L β 0 (psi L β 0)
  have hk : Bdd B := by
    simpa only [act_zero,B] using act_bdd hL hb 0 zero_le_one 0 (fun _ => 1) (fun _ => le_rfl)
  have he : Op L β 0 (B-R) 1 := by
    have h := ordinary_err hL hb₀ hb (θ:=0) zero_le_one (by rwa [ENNReal.ofReal_one]) ⊤
      (M:=fun _ => 1) zero_le_one (fun _ => by simp)
    rw [topmask,one_mul] at h
    exact h
  have hr : Op L β 0 R 1 := from_energy ((rank_energy hb 0 _).trans
    (pow_le_pow_left' (by
      rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (psi_le ..)) 2))
  have ho : Op L β 0 (mask L β ⊤ (fun _ => 1) B) 2 := by
    rw [topmask]
    intro v hv hn hs
    have h := Auxiliary120.square_add (wt L β) (Auxiliary77.operate (wt L β) (B-R) v) (Auxiliary77.operate (wt L β) R v)
    have hx A : Auxiliary77.operate (wt L β) (B-R) v A + Auxiliary77.operate (wt L β) R v A = Auxiliary77.operate (wt L β) B v A := by
      rw [show Auxiliary77.operate (wt L β) (B-R) v A = _ from Auxiliary120.operate_sub _ _ B R A
        (row_sum hb hk hn A) (row_sum hb (rk_bdd ..) hn A), sub_add_cancel]
    simp only [hx] at h
    exact h.trans ((add_le_add (mul_le_mul_right (he v hv hn hs) _) (mul_le_mul_right (hr v hv hn hs) _)).trans_eq
      (by rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]; ring))
  intro v hv hn hs
  obtain ⟨N,hN,hn⟩ := hn
  have hm := marked_square hL hb θ _ ho (capWeight L β (radius L β) 0) zero_le_one
    (fun E => by simp [capWeight,Auxiliary170.volumeMark]) t ht v hv hN hn hs
  have eq : sandwich (fun _ => True) (fun _ => 1) (tester L β θ t) = tester L β θ t := by
    funext x y; simp [sandwich]
  simp only [le_top,ENNReal.ofReal_one,one_mul] at hm
  rw [← eq]; exact hm

private def Size (L : ℕ) (β : ℝ≥0) (v : Shape → ℂ) (s : ℝ) :=
  squareSize (wt L β) v ≤ ENNReal.ofReal s ^ 2

private theorem Size.fin {v : Shape → ℂ} {s : ℝ} (h : Size L β v s) :
    squareSize (wt L β) v < ⊤ := lt_of_le_of_lt h (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

private theorem Size.pair {v u : Shape → ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hv : Size L β v s) (hu : Size L β u t) (ht : 0 ≤ t) :
    ‖Auxiliary77.pairing (wt L β) v u‖ ≤ s * t := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs ht),ofReal_norm,ENNReal.ofReal_mul hs]
  refine (squareSize_pair_bound _ (fun _ => ENNReal.toReal_nonneg) v u).trans (mul_le_mul' ?_ ?_)
  · exact (ENNReal.rpow_le_rpow hv (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by rw [← ENNReal.rpow_natCast_mul]; norm_num)
  · exact (ENNReal.rpow_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by rw [← ENNReal.rpow_natCast_mul]; norm_num)

private theorem Size.op {v : Shape → ℂ} {s : ℝ} {θ : Freq} {K : Kernel}
    (hv : Size L β v s) (hcov : ShapeCovariant θ v) (hb : Bounded v) (hk : Op L β θ K 2) :
    Size L β (Auxiliary77.operate (wt L β) K v) (2*s) := by
  unfold Size
  rw [ENNReal.ofReal_mul (by norm_num),mul_pow]
  exact (hk v hcov hb hv.fin).trans (mul_le_mul_right hv _)

private theorem Size.summable {v u : Shape → ℂ} {s t : ℝ}
    (hv : Size L β v s) (hu : Size L β u t) :
    Summable (fun A => (wt L β A:ℂ) * conj (v A) * u A) :=
  Auxiliary77.pair_abs (fun _ => ENNReal.toReal_nonneg)
    (squareSize_summable _ (fun _ => ENNReal.toReal_nonneg) _ hv.fin)
    (squareSize_summable _ (fun _ => ENNReal.toReal_nonneg) _ hu.fin)

private theorem test_change (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {K : Kernel} (hk : Bdd K) (ho : Op L β θ K 2) {v q : Shape → ℂ} {s : ℝ}
    (hv : Size L β v 1) (hq : Size L β q 1) (hd : Size L β (v-q) s) (hs : 0 ≤ s)
    (bv : Bounded v) (bq : Bounded q) (cv : ShapeCovariant θ v) (cq : ShapeCovariant θ q) :
    ‖Auxiliary77.pairing (wt L β) q (Auxiliary77.operate (wt L β) K q) -
      Auxiliary77.pairing (wt L β) v (Auxiliary77.operate (wt L β) K v)‖ ≤ 4*s := by
  let w := wt L β
  let F := Auxiliary77.operate w K
  let P := Auxiliary77.pairing w
  have cd : ShapeCovariant θ (v-q) := by
    intro A z; simp only [Pi.sub_apply,cv A z,cq A z,mul_sub]
  have bd : Bounded (v-q) := by
    obtain ⟨x,hx,bx⟩ := bv; obtain ⟨y,hy,by'⟩ := bq
    exact ⟨x+y,add_nonneg hx hy,fun A => (norm_sub_le ..).trans (add_le_add (bx A) (by' A))⟩
  have fv := hv.op cv bv ho
  have fq := hq.op cq bq ho
  have fd := hd.op cd bd ho
  have h₁ : P v (F v) - P q (F v) = P (v-q) (F v) := by
    unfold P Auxiliary77.pairing
    rw [← (hv.summable fv).tsum_sub (hq.summable fv)]
    simp only [Pi.sub_apply,map_sub,mul_sub,sub_mul]; rfl
  have h₂ : P q (F v) - P q (F q) = P q (F (v-q)) := by
    unfold P Auxiliary77.pairing
    rw [← (hq.summable fv).tsum_sub (hq.summable fq)]
    refine tsum_congr fun A => ?_
    simp only [F,Auxiliary77.operate,Pi.sub_apply,mul_sub]
    rw [(row_sum hb hk bv A).tsum_sub (row_sum hb hk bq A),mul_sub]
  rw [norm_sub_rev,← sub_add_sub_cancel (P v (F v)) (P q (F v)) (P q (F q)),h₁,h₂]
  exact (norm_add_le ..).trans ((add_le_add (hd.pair hs fv (by norm_num))
    (hq.pair zero_le_one fd (by positivity))).trans_eq (by ring))

private theorem diag_le (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    {v : Shape → ℂ} (k : ℕ) :
    ‖diag L β v k‖ₑ ≤ ENNReal.ofReal (radius L β ^ k) * squareSize (wt L β) v := by
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  rw [squareSize,← ENNReal.tsum_mul_left]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => ?_)
  simp only [eNorm_mul,Auxiliary140.enorm_conj,← ofReal_norm (↑(_ : ℝ):ℂ), Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg,wt,ENNReal.ofReal_toReal (Auxiliary1208.prob_ne_top hb A)]
  rw [← ofReal_norm (cm ..),pow_two]
  exact (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal (cm_le hr k A)) _) _).trans_eq (by ac_rfl)

private theorem diag_change (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    {v : Shape → ℂ} (bv : Bounded v) (bq : Bounded (Q L β v))
    {s : ℝ} (hs : 0 ≤ s) (hdiff : Size L β (v-Q L β v) s) (h1 : Size L β (v-Q L β v) 1) (k : ℕ) :
    ‖diag L β (Q L β v) k - diag L β v k‖ ≤ radius L β ^ k * s := by
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have h : diag L β v k - diag L β (Q L β v) k = diag L β (v-Q L β v) k := by
    rw [diag,diag,← (diag_sum hb hd bv k).tsum_sub (diag_sum hb hd bq k)]
    refine tsum_congr fun A => ?_
    simp only [Pi.sub_apply,Q]
    split_ifs <;> simp
  rw [norm_sub_rev,h,← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ radius L β ^ k * s),
    ofReal_norm,ENNReal.ofReal_mul (pow_nonneg hr k)]
  apply (diag_le hb hd k).trans
  apply mul_le_mul_right
  rcases le_total 1 s with hh|hh
  · exact le_trans h1 (by simpa using ENNReal.ofReal_le_ofReal hh)
  exact le_trans hdiff (pow_le_of_le_one (by positivity) (ENNReal.ofReal_le_one.mpr hh) (by decide))

end

/-- Common envelope for two factors and an error measured in its units. -/
private structure Close (x y : ℂ) (B e : ℝ) : Prop where
  left : ‖x‖ ≤ B
  right : ‖y‖ ≤ B
  diff : ‖x-y‖ ≤ B*e

private theorem Close.same {x : ℂ} {B e : ℝ} (hx : ‖x‖ ≤ B) (he : 0 ≤ e) : Close x x B e :=
  ⟨hx,hx,by rw [sub_self,norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hx) he⟩

private theorem Close.mul {x y u v : ℂ} {B C e f : ℝ} (h : Close x y B e) (k : Close u v C f) :
    Close (x*u) (y*v) (B*C) (e+f) := by
  have hB := (norm_nonneg _).trans h.left
  have hC := (norm_nonneg _).trans k.left
  refine ⟨by rw [norm_mul]; exact mul_le_mul h.left k.left (norm_nonneg _) hB,
    by rw [norm_mul]; exact mul_le_mul h.right k.right (norm_nonneg _) hB,?_⟩
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h.diff k.left (norm_nonneg _) ((norm_nonneg _).trans h.diff))
    (mul_le_mul h.right k.diff (norm_nonneg _) hB)).trans_eq (by ring)

private theorem Close.mono {x y : ℂ} {B C e f : ℝ} (h : Close x y B e)
    (hC : B ≤ C) (he : 0 ≤ e) (hf : e ≤ f) : Close x y C f :=
  ⟨h.left.trans hC,h.right.trans hC,h.diff.trans (mul_le_mul hC hf he ((norm_nonneg _).trans (h.left.trans hC)))⟩

omit [NeZero m] in
private theorem Close.prod {x y : Fin m → ℂ} {B : Fin m → ℝ} {e : ℝ}
    (h : ∀ i, Close (x i) (y i) (B i) e) :
    Close (∏ i, x i) (∏ i, y i) (∏ i, B i) (m*e) := by
  suffices ∀ s : Finset (Fin m), Close (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∏ i ∈ s, B i) (s.card*e) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact Close.same (by simp) le_rfl
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((s.card:ℝ)*e)]
    exact (h i).mul ih

private theorem diag_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    {v : Shape → ℂ} (hv : Size L β v 1) (k : ℕ) : ‖diag L β v k‖ ≤ radius L β ^ k := by
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  rw [← ENNReal.ofReal_le_ofReal_iff (pow_nonneg hr k),ofReal_norm]
  exact (diag_le hb hd k).trans (mul_le_of_le_one_right' (by simpa [Size] using hv))

private theorem Q_data (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    let u := vec L β θ
    let q := Q L β u
    Bounded q ∧ ShapeCovariant θ q ∧ Size L β u 1 ∧ Size L β q 1 ∧ Size L β (u-q) 1 := by
  intro u q
  have h : squareSize (wt L β) u ≤ 1 := by
    simp only [squareSize,u,vec,real_prob hb,← sq_sum hb]
    exact mark_fin hb θ
  simp only [Size,ENNReal.ofReal_one,one_pow]
  refine ⟨?_,?_,h,le_trans ?_ h,le_trans ?_ h⟩
  · obtain ⟨N,hN,hn⟩ := vec_bdd L β θ
    exact ⟨N,hN,fun A => by unfold q Q; split_ifs; exact hn A; simpa⟩
  · intro A z
    simp only [q,Q,good_shift,u,vec_cov L β θ A z]
    split_ifs <;> simp
  · refine tsum_le_tsum fun A => ?_
    simp only [q,Q]
    split_ifs <;> simp
  · refine tsum_le_tsum fun A => ?_
    simp only [q,Q,Pi.sub_apply]
    split_ifs <;> simp

private theorem tester_bound (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hp : F22.operatorProfileError L β 0 ≤ 1) (θ : Freq)
    (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) :
    ‖elem L β θ t (vec L β θ)‖ ≤ 2 := by
  have hv := (Q_data hb θ).2.2.1
  have h := hv.op (vec_cov L β θ) (vec_bdd L β θ) (test_op hL hb₀ hb hp θ t ht)
  exact (hv.pair zero_le_one h (by norm_num)).trans_eq (by norm_num)

private theorem mask_close (R : Rows m) (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (hp : F22.operatorProfileError L β 0 ≤ 1)
    {θ : Freq} {D s : ℝ} (hD : 2 ≤ D) (hr : ‖markRayleigh L β θ‖ ≤ D)
    (hs : 0 ≤ s) (hdiff : Size L β (vec L β θ-Q L β (vec L β θ)) s)
    (i : Fin m) : Close (piece R L β θ (Q L β (vec L β θ)) i) (piece R L β θ (vec L β θ) i)
      (D^2 * radius L β ^ (R.a i + R.b i)) (2*s) := by
  obtain ⟨bq,cq,hv,hq,h1⟩ := Q_data hb θ
  have bv := vec_bdd L β θ
  have cv := vec_cov L β θ
  have hrad : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have h2 : 2 ≤ D^2 := by nlinarith
  by_cases hi : i ∈ R.J
  · simp only [piece,hi,ite_true,(R.sep _ hi).1,(R.sep _ hi).2.2.1,Nat.zero_add,pow_zero,mul_one]
    have ho := test_op hL hb₀ hb hp θ (R.t i) (R.ht i)
    have hk := act_bdd hL hb θ hrad 0 _ (R.ht i)
    refine ⟨(hq.pair zero_le_one (hq.op cq bq ho) (by norm_num)).trans (by linarith),
      (tester_bound hL hb₀ hb hp θ _ (R.ht i)).trans h2,?_⟩
    exact (test_change hb hk ho hv hq hdiff hs bv bq cv cq).trans (by nlinarith [mul_le_mul_of_nonneg_right h2 hs])
  have hc : ‖R.co L β θ i‖ ≤ D^2 * radius L β ^ R.b i := by
    unfold Rows.co
    split_ifs with h
    · rw [h,pow_zero,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      exact (psi_le ..).trans (by linarith)
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr _) (diag_bound hb hd hv _) (norm_nonneg _) (sq_nonneg _)
  simp only [piece,hi,ite_false,pow_add]
  rw [show D^2 * (radius L β ^ R.a i * radius L β ^ R.b i) =
    radius L β ^ R.a i * (D^2 * radius L β ^ R.b i) by ring,two_mul]
  refine Close.mul ?_ (Close.same hc hs)
  split_ifs with hp'
  · exact Close.same (by rw [show R.a i = 0 by simpa using (R.sep _ hp').2.1,pow_zero,norm_one]) hs
  exact ⟨diag_bound hb hd hq _,diag_bound hb hd hv _,diag_change hb hd bv bq hs hdiff h1 _⟩

private noncomputable abbrev head (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) (i : Fin m)
    (X Y : Shape) : ℂ :=
  let mark := cm L β (radius L β)
  let actual := ∑' z : Auxiliary1208.Site, mFourier z θ * markedContactKernel L β
    (fun η E x y => finLift (mark (R.b i)) E * (R.t i (pivotalDist η x y) : ℂ)) X.val (z +ᵥ Y.val) /
      ((flowG L β ^ 2 * chiReal L β * X.val.card * Y.val.card : ℝ) : ℂ)
  mark (R.a i) X.val * (if i ∈ R.J then actual else
    (if R.b i = 0 then ((profilePsi (Auxiliary727.freq L β θ)^2:ℝ):ℂ)
     else markRayleigh L β θ ^ 2 * scalar L β θ (radius L β) (R.b i)) *
       vec L β θ X * conj (vec L β θ Y))

private noncomputable abbrev restricted (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) (i : Fin m)
    (X Y : Shape) : ℂ :=
  if boundaryOverlapWeight L β X.val ≤ cutLevel L β ∧ boundaryOverlapWeight L β Y.val ≤ cutLevel L β
  then head R L β θ i X Y else 0

private theorem trace_eval (R : Rows m) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : TestSeries L β) (hd : 0 < flowLambda L β) {θ : Freq} (hp : 0 < phi L β θ) :
    (Summable (terms L β (head R L β θ)) ∧ Summable (terms L β (restricted R L β θ)) ∧
      (∀ j ∈ R.J, Integrable (fun ω =>
        (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ (cluster ω 0)) *
         markedBlock L β (fun η _ x y => (R.t j (pivotalDist η x y) : ℂ))
           (normalizedMark L β θ) (cluster ω 0)) (percolationMeasure L β)) ∧
      (∑' A, terms L β (head R L β θ) A) = R.leading L β θ) ∧
    R.draft L β θ = ∏ i, piece R L β θ (Q L β (vec L β θ)) i := by
  let u := vec L β θ
  have hh : head R L β θ = kernels R L β θ u := by
    funext i A C
    by_cases hi : i ∈ R.J
    · simp only [head,kernels,hi,ite_true,(R.sep _ hi).2.2.1,tester,act]
      rw [cappedBlock_eq hL hb _ _ _ (R.ht i)]
    simp only [head,kernels,hi,ite_false,Rows.co,psi,Auxiliary727.psi_eq,u]
  have he : terms L β (restricted R L β θ) = terms L β (kernels R L β θ (Q L β u)) := by
    unfold restricted
    rw [hh]
    exact funext (masked_terms R θ)
  change _ ∧ (∑' A, terms L β (restricted R L β θ) A) = _
  rw [he,hh]
  have h := factorize R hL hb hd θ (vec_bdd L β θ)
  have q := factorize R hL hb hd θ (Q_data hb θ).1
  exact ⟨⟨h.summable,q.summable,fun j _ => tested_integrable hL hb θ _ (R.ht j),
    h.tsum_eq.trans (leading_eq R hL hb hs hd hp)⟩,q.tsum_eq⟩

end Auxiliary2986.LeadingMarkedTraceWord
end Z6
end
