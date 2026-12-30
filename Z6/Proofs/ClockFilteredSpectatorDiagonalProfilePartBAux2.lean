module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding

import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import all Z6.Proofs.ClockOrderedContactSwitching
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.StoppedClockScalarSourcesProfile
import all Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import all Z6.Proofs.ClockGeometricFiniteCut
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Evolution.ContactoperatorSelfAdjointAux
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Evolution.MarkedAttachmentMeansAux
import all Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux
import all Z6.Proofs.StoppedClockVolumeSourceExteriorMarkProfile

import all Z6.Proofs.ClockFilteredSpectatorDiagonalProfilePartBAux

/-! # Identification and filtering of the capped cut law -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise Topology ComplexConjugate
namespace Z6

namespace Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartB
open Set Auxiliary107 TreeWitnesses
open Auxiliary574 (Shape tupleEvent rootFactor)
open Auxiliary752 (Lab closed opened cut chain_iff rate mid total mid_meas switch_one count PathT fits
  inside EL edges labels path_edges first second tuple_eq graph coeff)
noncomputable section
variable {L d : ℕ} {β : ℝ≥0}
open Auxiliary170 (edgeWeight)
private lemma link_prod (L : ℕ) (A : Shape) (X : PathT d) :
    links L A X = mergeRate L A (X 0) * mergeRate L (X (Fin.last d)) A := by
  have e (D : Shape) : mergeRate L A D = ∑ x ∈ D, ENNReal.ofReal (attachWeight L A x) := by
    rw [Auxiliary45.mergeRate_symm,mergeRate,Finset.tsum_subtype' D (fun x =>
      ∑' y : (A : Set Site), ENNReal.ofReal (interaction L (y-x)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.tsum_subtype' A (fun y => ENNReal.ofReal (interaction L (y-x))),attachWeight,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
    exact Finset.sum_congr rfl fun y _ => by rw [← Bridge.interaction_neg L (y-x),neg_sub]
  have hn (x) : 0 ≤ attachWeight L A x := Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _
  rw [Auxiliary45.mergeRate_symm L (X (Fin.last d)) A,e,e]
  simp only [links,weight,Finset.sum_mul,Finset.mul_sum,ENNReal.ofReal_mul (hn _)]
  rw [Finset.sum_comm]
private def E (L : ℕ) (D : Fin (d+2) → Shape) (ℓ : Fin (d+2) → EL) :=
  ∏ i, edgeWeight L (D i) (D (finRotate _ i)) (ℓ i)
private lemma factor (L : ℕ) (A : Shape) (X : PathT d) (x y : EL) (p : Lab d) :
    E L (pack A X) (Fin.cons x (Fin.snoc (edges p) y)) =
    edgeWeight L A (X 0) x * edgeWeight L (X (Fin.last d)) A y *
      (if fits X p then rate L p else 0) := by
  rw [← path_edges,E,Fin.prod_univ_castSucc,finRotate_last]
  simp only [Auxiliary574.rot]
  rw [Fin.prod_univ_succ]
  simp only [pack,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,
    ← Fin.succ_castSucc,← Fin.succ_last,Fin.snoc_castSucc,Fin.snoc_last]
  ac_rfl
private lemma cutEdges (hd : 3 ≤ d) (w : ℕ → ℝ≥0∞) (A : Shape) (X : PathT d) (ω : Bond → Bool) :
    (∑' ℓ, E L (pack A X) ℓ * w (pivotalDist ω (ℓ ⟨2,by omega⟩).2 (ℓ ⟨3,by omega⟩).1)) =
      inside L w X ω * links L A X := by
  rw [link_prod,← Auxiliary682.middle,← Auxiliary682.middle,
    ← (Fin.consEquiv (fun _ : Fin (d+2) => EL)).tsum_eq,tsum_prod']
  simp only [← mul_assoc,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← (Fin.snocEquiv (fun _ : Fin (d+1) => EL)).tsum_eq,tsum_prod']
  refine tsum_congr fun y => ?_
  rw [labels]
  simp only [inside,← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [Fin.consEquiv_apply,Fin.snocEquiv_apply,factor,mid,dite_eq_left hd]
  have h (i : Fin d) : (Fin.cons x (Fin.snoc (edges p) y) : Fin (d+2) → EL) i.castSucc.succ = edges p i := by simp
  rw [show (⟨2,by omega⟩ : Fin (d+2)) = (first hd).castSucc.succ from rfl,
    show (⟨3,by omega⟩ : Fin (d+2)) = (second hd).castSucc.succ from rfl,h,h]
  unfold edges; ac_rfl

private abbrev Cap := Shape → Site → Site → ℝ≥0
private def marks (cap : Cap) (A : Shape) := ∑ x ∈ A, ∑ y ∈ A, (cap A x y : ℝ≥0∞)
private def a (n : ℕ) (i : Fin n) := if i.val = 0 then 2 else 0
private def test {n : ℕ} (h : 3 < n) (cap : Cap) (w : ℕ → ℝ≥0∞) : LabelledTest (graph n) (a n) :=
  fun η D ℓ v =>
    let j : Fin n := ⟨0,by omega⟩
    let i : Fin n := ⟨3,h⟩
    (cap (D j) (v j ⟨0,by exact Nat.zero_lt_succ _⟩) (v j ⟨1,by exact Nat.lt_succ_self _⟩) : ℝ≥0∞) *
      w (pivotalDist (η i) (ℓ ((finRotate n).symm i)).2 (ℓ i).1)

private def verts (d : ℕ) : Site × Site ≃ ((i : Fin (d+2)) → Fin (a (d+2) i) → Site) where
  toFun t _ j := if j.val = 0 then t.1 else t.2
  invFun v := (v 0 ⟨0,by simp [a]⟩,v 0 ⟨1,by simp [a]⟩)
  left_inv _ := rfl
  right_inv v := by
    funext i j
    have h := j.isLt
    simp only [a] at h
    split at h
    next e =>
      have hi : i = 0 := Fin.ext e
      subst i
      dsimp only
      split
      · congr 1; apply Fin.ext; change 0 = j.val; omega
      congr 1; apply Fin.ext; change 1 = j.val; omega
    omega
private lemma vertex (hd : 3 ≤ d) (w : ℕ → ℝ≥0∞) (cap : Cap)
    (D : Fin (d+2) → Shape) (ω : Bond → Bool) :
    labelledWeight L (graph (d+2)) (a (d+2)) (test (by omega) cap w) (fun _ => ω) D =
    (∑' ℓ : Fin (d+2) → EL, E L D ℓ * w (pivotalDist ω
      (ℓ ⟨2,by omega⟩).2 (ℓ ⟨3,by omega⟩).1)) * marks cap (D 0) := by
  unfold labelledWeight
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  rw [← (verts d).tsum_eq,tsum_prod']
  have rot : (finRotate (d+2)).symm ⟨3,by omega⟩ = ⟨2,by omega⟩ :=
    (Equiv.symm_apply_eq _).mpr (Auxiliary574.rot (⟨2,by omega⟩ : Fin (d+1))).symm
  have hv (x y) : (∀ i s, verts d (x,y) i s ∈ D i) ↔ x ∈ D 0 ∧ y ∈ D 0 := by
    refine ⟨fun h => ⟨h 0 ⟨0,by simp [a]⟩,h 0 ⟨1,by simp [a]⟩⟩,?_⟩
    rintro ⟨hx,hy⟩ i j
    have hi : i = 0 := Fin.ext (by change i.val = 0; have := j.isLt; simp only [a] at this; split at this <;> omega)
    subst i
    change (if j.val = 0 then x else y) ∈ D 0; split <;> assumption
  simp only [Fintype.prod_ite_zero,Finset.prod_const_one,hv,test,rot,E,edgeWeight]
  rw [tsum_eq_sum (s := D 0) (fun x hx => by simp [hx]),marks,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [tsum_eq_sum (s := D 0) (fun y hy => by simp [hy]),Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [hx,hy,and_self,ite_true,mul_one]
  rw [← mul_assoc,mul_right_comm]; split_ifs <;> rfl

private abbrev mass (L : ℕ) (β : ℝ≥0) (n : ℕ) (h : 3 < n) (F : LabelledTest (graph n) (a n)) :=
  exposureSum L β (graph n) ⟨0,by change 0 < n; omega⟩
    (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) (a n) F
private lemma exposed (hd : 3 ≤ d) (w : ℕ → ℝ≥0∞) (cap : Cap) :
    mass L β (d+2) (by omega) (test (by omega) cap w) = raw L β d w (marks cap) := by
  have pack_sum (g : (Fin (d+2) → Shape) → ℝ≥0∞) :
      ∑' D, g D = ∑' A, ∑' X : PathT d, g (pack A X) := by
    rw [← (Fin.consEquiv (fun _ : Fin (d+2) => Shape)).tsum_eq,tsum_prod']; rfl
  let term (A : Shape) (X : PathT d) (ω : Bond → Bool) :=
    (tupleEvent (pack A X)).indicator (inside L w X) ω *
      links L A X * marks cap A * rootFactor 0 A
  have hi (X : PathT d) : Measurable (inside L w X) :=
    Measurable.tsum fun p => (mid_meas p w).const_mul _
  have hm (A X) : Measurable (term A X) :=
    ((((hi X).indicator (Auxiliary574.tupleEvent_meas _)).mul_const _).mul_const _).mul_const _
  let g (ω) := ∑' A, ∑' X, term A X ω
  have hg : Measurable g := Measurable.tsum fun A => Measurable.tsum (hm A)
  trans ∫⁻ ω : Option (Fin (d+2)) → Bond → Bool, g (ω none) ∂Measure.pi fun _ => percolationMeasure L β
  · unfold mass exposureSum
    refine lintegral_congr fun ω => ?_
    rw [pack_sum]
    refine tsum_congr fun A => tsum_congr fun X => ?_
    rw [vertex hd w cap,cutEdges hd w]
    simp only [term,tupleEvent,mem_ofPred_eq,rootFactor,indicator_apply,Finset.mem_coe,pack,
      show (⟨0,by omega⟩ : Fin (d+2)) = 0 from rfl, Fin.cons_zero,div_eq_mul_inv,ite_and]
    split_ifs <;> simp
  rw [(measurePreserving_eval (fun _ : Option (Fin (d+2)) => percolationMeasure L β) none).lintegral_comp hg]
  unfold g raw
  rw [lintegral_tsum fun A => (Measurable.tsum (hm A)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_tsum fun X => (hm A X).aemeasurable]
  refine tsum_congr fun X => ?_
  have h := (hi X).indicator (Auxiliary574.tupleEvent_meas (pack A X))
  unfold term
  rw [lintegral_mul_const _ ((h.mul_const _).mul_const _),lintegral_mul_const _ (h.mul_const _),
    lintegral_mul_const _ h]

private lemma sum_a {n : ℕ} (h : 3 < n) : ∑ i, a n i = 2 := by
  let j : Fin n := ⟨0, by omega⟩
  have e (i : Fin n) : a n i = if i = j then 2 else 0 := by simp [a,j,Fin.ext_iff]
  simp [e]

private lemma mass_bound {n : ℕ} (h : 3 < n) (cap : Cap) (hc : ∀ A u v, cap A u v ≤ 1) :
    mass L β n h (test h cap (fun _ => 1)) ≤ mass L β n h (fun _ _ _ _ => 1) := by
  refine lintegral_mono fun ω => tsum_le_tsum fun D => ?_
  split
  · refine ENNReal.div_le_div_right (tsum_le_tsum fun ℓ =>
      tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp [test,hc]
  exact le_rfl

private lemma closure_cut (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hu : 0 ≤ cycleUnitU L β 2) (hd : 3 ≤ d)
    (n : ℕ) (hn' : 3 < n) (he : n = d+2) (cap : Cap)
    (hc : ∀ A u v, cap A u v ≤ 1)
    (ht : ∀ A u v y, cap (y +ᵥ A) (y + u) (y + v) = cap A u v)
    (hm : mass L β n hn' (fun _ _ _ _ => 1) < ⊤) :
    Integrable (coeff (clockScale L β) d (fun _ => 1)) (law L β (marks cap)) ∧
    ∀ t : ℕ → ℝ, (∀ i, 0 ≤ t i) →
      exposureG L β (graph n) ⟨0,by change 0 < n; omega⟩ (a n)
        (test hn' cap (fun i => ENNReal.ofReal (t i))) =
      ∫ N, coeff (clockScale L β) d t N ∂law L β (marks cap) := by
  subst n
  have hf (A : Shape) (z : Site) : marks cap (A.image (· + z)) = marks cap A := by
    have e : A.image (· + z) = z +ᵥ A := by
      rw [Finset.vadd_finset_def]; congr 1; exact funext fun x => add_comm x z
    simp only [marks,Finset.sum_image (add_left_injective z).injOn]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [e,add_comm x,add_comm y,ht]
  let s := switchingFactor L β
  let u := clockScale L β
  have hs : 0 < s := Auxiliary631.switchingFactor_pos hL hb
  have hU : cycleUnitU L β (d+2) = u ^ d * s ^ d * cycleUnitU L β 2 := by
    rw [← mul_pow,show u * s = flowG L β * chiReal L β from div_mul_cancel₀ _ hs.ne']
    simp only [cycleUnitU,pow_add]; ring
  let μ := law L β (marks cap)
  have eq (t : ℕ → ℝ) (h : ∀ j, 0 ≤ t j) :
      (∫⁻ N, ENNReal.ofReal (coeff u d t N) ∂μ) =
      raw L β d (fun i => ENNReal.ofReal (t i)) (marks cap) *
        ENNReal.ofReal (cycleUnitU L β (d+2))⁻¹ := by
    have e (N) : ENNReal.ofReal (coeff u d t N) =
        ENNReal.ofReal (u^d)⁻¹ * total d (fun i => ENNReal.ofReal (t i)) N := by
      rw [coeff,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun _ _ => h _)]
      rfl
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,source _ _ hf,raw_src hL hb hβ,hU]
    rw [mul_inv,mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    have cancel : ENNReal.ofReal (s^d) * ENNReal.ofReal (s^d)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]
    change _ = ENNReal.ofReal (s^d) * _ * _
    conv_lhs => rw [← one_mul (ENNReal.ofReal _ * _),← cancel]
    ac_rfl
  have hp (t : ℕ → ℝ) (h : ∀ j, 0 ≤ t j) : 0 ≤ᵐ[μ] coeff u d t :=
    ae_of_all _ fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => h _)
  constructor
  · refine ⟨(measurable_of_countable _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hp _ (fun _ => zero_le_one))).mpr ?_⟩
    rw [eq _ (fun _ => zero_le_one)]
    simp only [ENNReal.ofReal_one,← exposed hd]
    exact ENNReal.mul_lt_top ((mass_bound hn' cap hc).trans_lt hm) ENNReal.ofReal_lt_top
  intro t h
  rw [integral_eq_lintegral_of_nonneg_ae (hp t h) (measurable_of_countable _).aestronglyMeasurable,
    eq t h,← exposed hd,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (by rw [hU]; positivity)),
    ← div_eq_mul_inv,exposureG,exposureUnit,sum_a hn']
  norm_num [mass,graph]

private abbrev big := Metric.ball (1/4 : ℂ) (1/4)
private theorem big_re {z : ℂ} (hz : z ∈ big) : 0 ≤ z.re := by
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
  have h := (Complex.re_le_norm _).trans hz.le
  norm_num at h
  linarith

private theorem geom {n : ℝ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z - 1/4‖ ≤ 1/4) (N : ℕ) : ‖clockTest n z N‖ ≤ 1 := by
  have hp : 0 < n := zero_lt_one.trans_le hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  change ‖(1 - z / (n : ℂ)) ^ N‖ ≤ 1
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  rw [show 1 - z / (n : ℂ) = ((n : ℂ) - z)/n by rw [sub_div, div_self hn'], norm_div,
    Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_one hp]
  have eq : ‖(n : ℂ) - 1 / 4‖ = n - 1/4 := by
    rw [show (n : ℂ) - 1/4 = ((n - 1/4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  exact (norm_sub_le_norm_sub_add_norm_sub (n : ℂ) (1/4) z).trans
    (by rw [eq, norm_sub_rev (1/4 : ℂ) z]; linarith)

private theorem radial {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : 0 ≤ z.re) :
    1 + z * (r : ℂ) ≠ 0 ∧ ‖clockRadialKernel z r‖ ≤ 1 := by
  have h : 1 ≤ ‖1 + z * (r : ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [mul_nonneg hz hr]
  refine ⟨norm_pos_iff.mp (zero_lt_one.trans_le h), ?_⟩
  change ‖(1 + z * (r : ℂ))⁻¹‖ ≤ 1
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

private abbrev Space := EuclideanSpace ℝ (Fin 6)

private theorem psi (w : Space) : 0 ≤ profilePsi w ∧ profilePsi w ≤ 1 := by
  unfold profilePsi
  have h : 1 ≤ 1 + ‖w‖ ^ 2 / 12 := le_add_of_nonneg_right (by positivity)
  exact ⟨by positivity, (div_le_one (by linarith)).2 h⟩

open Auxiliary706
private lemma reg_lift (F : ℂ → ℂ) (f : ℝ → ℝ) (he : ∀ y : ℝ, F y = (f y : ℂ))
    (hd : ∀ z ∈ big, DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 1) (q : ℕ) :
    Regular J (fun x => (-x)^q * f x) 1 := by
  apply regular_lift (fun z => (-z)^q * F z)
  · intro y; rw [he,← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  intro x hx z hz
  have h : z ∈ big := by
    rw [big,Metric.mem_ball]
    have e : dist (x : ℂ) (1/4) ≤ 1/16 := by
      rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    linarith [Metric.mem_closedBall.mp hz,dist_triangle z (x : ℂ) (1/4)]
  have hn : ‖z‖ ≤ 1 := by
    have e := norm_le_norm_sub_add z (1/4 : ℂ)
    have h' := Metric.mem_ball.mp h
    rw [dist_eq_norm] at h'
    norm_num at e; linarith
  rw [norm_mul,norm_pow,norm_neg]
  exact ⟨(by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (-z)^q) z).mul (hd z h).1,
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) q) (hd z h).2).trans
      ((pow_le_one₀ (norm_nonneg z) hn).trans (by norm_num : (1:ℝ) ≤ 2))⟩

private lemma reg_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i, Regular J (f i) 1) : Regular J (fun x => ∑ i ∈ S, f i x) (∑ _i ∈ S, 1) := by
  intro n x hx
  have he : iteratedDeriv n (fun x => ∑ i ∈ S, f i x) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ S, iteratedDeriv n (f i) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact iteratedDeriv_fun_sum fun i _ => (h i).smooth isOpen_Ioo hy _
  rw [he.eq_of_nhds,Finset.mul_sum]
  exact ⟨(DifferentiableAt.fun_sum fun i _ => (h i n x hx).1).congr_of_eventuallyEq he,
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i n x hx).2)⟩

private lemma reg_coeff {u : ℝ} (hu : 1 ≤ u) (q N : ℕ) :
    Regular J (fun x => (-x)^q * coeff u q (clockTest u x) N) (coeff u q (fun _ => 1) N) := by
  let g (E : Finset ℕ) := if 3 ≤ q then (Auxiliary650.gapSet N E 2).card else 0
  have h (E) := reg_lift (fun z => clockTest u z (g E)) (fun x => clockTest u x (g E))
    (by simp [clockTest]) (fun z hz => ⟨by unfold clockTest; fun_prop,
      geom hu (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le) _⟩) q
  have hp : 0 < u := zero_lt_one.trans_le hu
  have e := (reg_sum ((Finset.range N).powersetCard q) _ h).mul (u^q)⁻¹
  rw [Real.norm_of_nonneg (by positivity)] at e
  simp only [coeff,mul_left_comm ((-_)^q) (u^q)⁻¹,Finset.mul_sum]
  simpa only [g,Finset.mul_sum,mul_left_comm ((-_)^q) (u^q)⁻¹] using e

private lemma poly_zero {m q : ℕ} (hm : q ≤ m) (b : ℕ → ℝ) :
    clockFilter m (fun z : ℝ => ∑ i ∈ Finset.range q, (-z)^i * b i) = 0 := by
  have h (i) (_ : i ∈ Finset.range q) : ContDiffAt ℝ m (fun z : ℝ => (-z)^i * b i) (1/4) :=
    by fun_prop
  rw [clockFilter,iteratedDeriv_fun_sum h,Finset.sum_eq_zero,smul_zero]
  intro i hi
  have hi' := (Finset.mem_range.mp hi).trans_le hm
  rw [show (fun z : ℝ => (-z)^i * b i) = fun z => (-1:ℝ)^i * z^i * b i by funext z; rw [neg_pow]]
  simp only [iteratedDeriv_mul_const_field,
    iteratedDeriv_const_mul_field,iteratedDeriv_pow,Nat.descFactorial_eq_zero_iff_lt.mpr hi',
    Nat.cast_zero,zero_mul,mul_zero]

private lemma through {X : Type} [MeasurableSpace X] {μ : Measure X}
    (m : ℕ) (F : X → ℝ → ℝ) {B : X → ℝ}
    (hi : Integrable B μ) (hr : ∀ a, Regular J (F a) (B a))
    (hm : ∀ x ∈ J, AEStronglyMeasurable (fun a => F a x) μ) :
    ContDiffAt ℝ m (fun x => ∫ a, F a x ∂μ) (1/4) ∧
    clockFilter m (fun x => ∫ a, F a x ∂μ) = ∫ a, clockFilter m (F a) ∂μ := by
  obtain ⟨h,e⟩ := integral_regular isOpen_Ioo F hi (ae_of_all _ hr) hm
  refine ⟨h.smooth isOpen_Ioo quarter m,?_⟩
  simp only [clockFilter,smul_eq_mul,(e m _ quarter).2, integral_const_mul]

open Auxiliary752 (coeff)
open Auxiliary706

private lemma filter_eq {u : ℝ} (hu : 1 ≤ u) {m q : ℕ} (hm : q ≤ m)
    {ν : Measure ℕ} (hi : Integrable (coeff u q (fun _ => 1)) ν)
    (cut : ∀ N, ∀ᶠ x in 𝓝 (1/4 : ℝ), clockTest u x N =
      (∑ i ∈ Finset.range q, (-x)^i * ((u^i)⁻¹ * (N.choose i : ℝ))) +
        (-x)^q * coeff u q (clockTest u x) N)
    {μ : Measure Space} (p : Space → ℝ)
    (hp : Integrable (fun w => profilePsi w ^ (q+2) * p w) μ)
    (hk : ∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun z : ℝ => (-z)^q * clockRadialKernel z r) =
      (r^q)⁻¹ * clockFilterKernel m r) :
    clockFilter m (fun x : ℝ => (-x)^q * ((∫ N, coeff u q (clockTest u x) N ∂ν) -
      ∫ w, profilePsi w ^ (q+2) * p w * clockRadialKernel x (profilePsi w) ∂μ)) =
    (∫ N, clockFilter m (fun x : ℝ => clockTest u x N) ∂ν) -
      ∫ w, profilePsi w ^ 2 * p w * clockFilterKernel m (profilePsi w) ∂μ := by
  let F (N : ℕ) (x : ℝ) := (-x)^q * coeff u q (clockTest u x) N
  let ρ w := profilePsi w ^ (q+2) * p w
  let G (w : Space) (x : ℝ) := ρ w * ((-x)^q * clockRadialKernel x (profilePsi w))
  obtain ⟨hf,ef⟩ := through m F hi (reg_coeff hu q)
    (fun _ _ => (measurable_of_countable _).aestronglyMeasurable)
  have hr (w) : Regular J (G w) ‖ρ w‖ := by
    have h := reg_lift (fun z => clockRadialKernel z (profilePsi w))
      (fun x => clockRadialKernel x (profilePsi w)) (by simp [clockRadialKernel])
      (fun z hz => by
        obtain ⟨hn,hl⟩ := radial (psi w).1 (big_re hz)
        exact ⟨by change DifferentiableAt ℂ (fun y => (1 + y * (profilePsi w : ℂ))⁻¹) z; fun_prop,hl⟩) q
    simpa only [mul_one] using h.mul (ρ w)
  obtain ⟨hg,eg⟩ := through m G hp.norm hr fun x _ =>
    hp.aestronglyMeasurable.mul (show Measurable (fun w : Space =>
      (-x)^q * clockRadialKernel x (profilePsi w)) by
        change Measurable (fun w : Space => (-x)^q * (1 + x * profilePsi w)⁻¹)
        unfold profilePsi; fun_prop).aestronglyMeasurable
  have e (x : ℝ) : (-x)^q * ((∫ N, coeff u q (clockTest u x) N ∂ν) -
      ∫ w, ρ w * clockRadialKernel x (profilePsi w) ∂μ) =
      (∫ N, F N x ∂ν) - ∫ w, G w x ∂μ := by
    simp only [F,G,mul_sub,← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  simp_rw [show ∀ w, profilePsi w ^ (q+2) * p w = ρ w from fun _ => rfl,e]
  rw [filter_sub hf hg,ef,eg]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun N => ?_)
    dsimp only
    rw [filter_congr (cut N) m, filter_add (by fun_prop) ((reg_coeff hu q N).smooth isOpen_Ioo quarter m),
      poly_zero hm,zero_add]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h : 0 < profilePsi w := by unfold profilePsi; positivity
  dsimp only [G,ρ]
  rw [filter_mul,hk _ ⟨h,(psi w).2⟩,pow_add]
  field_simp

private abbrev disk := Metric.closedBall (1 / 4 : ℂ) (1 / 8)

private abbrev FilterBound (m : ℕ) : Prop :=
  ∀ (H : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ H disk →
    (∀ z ∈ disk, ‖H z‖ ≤ M) →
    (∀ x ∈ Icc (1/8 : ℝ) (3/8), ‖H (x : ℂ)‖ ≤ ε) →
    ‖clockFilter m H‖ ≤ 8 ^ m * Real.sqrt (M * ε)

private lemma weighted {u c C D : ℝ} (hu : 0 < u) (hC : 0 < C) (hD : 0 < D)
    (q m : ℕ) (E : ℂ → ℂ) (e : ℝ → ℝ)
    (ha : AnalyticOnNhd ℂ E disk) (hd : ∀ z ∈ disk, ‖E z‖ ≤ D)
    (he : ∀ x ∈ Icc (0:ℝ) (1/2), E x = (e x : ℂ) ∧ |e x| ≤ C * u ^ c)
    (transfer : FilterBound m) :
    |clockFilter m (fun x : ℝ => (-x)^q * e x)| ≤
      (C+D) * 8 ^ m * u ^ (c/2) := by
  let H (z : ℂ) := (-z)^q * E z
  have ana : AnalyticOnNhd ℂ H disk :=
    fun z hz => (analyticAt_id.neg.pow _).mul (ha z hz)
  have bound (z) (hz : z ∈ disk) : ‖H z‖ ≤ C+D := by
    have hb : ‖z‖ ≤ 1 := by
      have h := norm_le_norm_sub_add z (1/4 : ℂ)
      rw [disk,Metric.mem_closedBall,dist_eq_norm] at hz
      norm_num at h; linarith
    unfold H
    rw [norm_mul,norm_pow,norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)).trans
      ((hd z hz).trans (le_add_of_nonneg_left hC.le))
  have eq (x : ℝ) (hx : x ∈ Icc (1/8 : ℝ) (3/8)) :
      H x = (( (-x)^q * e x : ℝ) : ℂ) ∧ ‖H x‖ ≤ (C+D) * u^c := by
    obtain ⟨h₁,h₂⟩ := he x ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h : H x = (((-x)^q * e x : ℝ) : ℂ) := by simp [H,h₁]
    refine ⟨h,?_⟩
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))).trans (h₂.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)))
  have h := transfer H _ _ ana bound (fun x hx => (eq x hx).2)
  have hp : AnalyticAt ℂ H ((1/4 : ℝ) : ℂ) := by
    push_cast; exact ana _ (Metric.mem_closedBall_self (by norm_num))
  have hnear : (fun x : ℝ => (-x)^q * e x) =ᶠ[𝓝 (1/4:ℝ)] fun y : ℝ => (H y).re := by
    filter_upwards [Icc_mem_nhds (by norm_num : (1/8:ℝ) < 1/4) (by norm_num : (1/4:ℝ) < 3/8)]
      with x hx
    rw [(eq x hx).1,Complex.ofReal_re]
  rw [Auxiliary706.filter_congr hnear m]
  refine le_trans ?_ (h.trans_eq ?_)
  · rw [clockFilter,clockFilter,smul_eq_mul,smul_eq_mul,abs_mul,norm_mul,
      Auxiliary706.real_iter (F := H) (fun _ => rfl) hp,← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
  rw [← mul_assoc (C+D),Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self (by positivity),
    Real.sqrt_eq_rpow,← Real.rpow_mul hu.le,mul_one_div]
  ring

private def extend (G : (ℕ → ℝ≥0∞) → ℝ) (n : ℝ) (z : ℂ) :=
  let part (p : ℂ → ℝ) := G (fun j => ENNReal.ofReal (p (clockTest n z j)))
  ((part Complex.re - part (fun u => -u.re) : ℝ) : ℂ) +
    Complex.I * ((part Complex.im - part (fun u => -u.im) : ℝ) : ℂ)

private lemma real_eq (G : (ℕ → ℝ≥0∞) → ℝ) (h0 : G (fun _ => 0) = 0)
    {n x : ℝ} (hn : 1 ≤ n) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    (∀ j, 0 ≤ clockTest n x j) ∧
      extend G n x = (G (fun j => ENNReal.ofReal (clockTest n x j)) : ℂ) := by
  have h (j : ℕ) : 0 ≤ clockTest n x j := pow_nonneg (sub_nonneg.mpr
    ((div_le_one (by linarith : 0 < n)).mpr (by linarith [hx.2]))) j
  have e (j) : clockTest n (x : ℂ) j = ((clockTest n x j : ℝ) : ℂ) := by simp [clockTest]
  exact ⟨h,by simp only [extend,e,Complex.ofReal_re,Complex.ofReal_im,
    fun j => ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (h j)),h0,sub_zero,neg_zero,sub_self,
    Complex.ofReal_zero,mul_zero,add_zero]⟩

private lemma filtered_error {n lam c C D : ℝ} (hn : 1 ≤ n) (hlam : 0 < lam)
    (hC : 0 < C) (hD : 0 < D) {q m : ℕ} (hqm : q ≤ m) {ν : Measure ℕ} {μ : Measure Space}
    {G : (ℕ → ℝ≥0∞) → ℝ} (hG : G (fun _ => 0) = 0)
    {ρ p : Space → ℝ} (hρ : ρ = fun w => profilePsi w ^ (q + 2) * p w)
    (hi : Integrable (coeff n q (fun _ => 1)) ν)
    (hcut : ∀ t : ℕ → ℝ, (∀ j, 0 ≤ t j) →
      G (fun j => ENNReal.ofReal (t j)) = ∫ N, coeff n q t N ∂ν)
    (hfinite : ∀ x ∈ Icc 0 n, ∀ N, clockTest n x N =
      (∑ i ∈ Finset.range q, (-x)^i * ((n^i)⁻¹ * (N.choose i : ℝ))) +
        (-x)^q * coeff n q (clockTest n x) N)
    (hk : ∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun z : ℝ => (-z)^q * clockRadialKernel z r) =
      (r^q)⁻¹ * clockFilterKernel m r)
    (hreal : ∀ x ∈ Icc (0 : ℝ) (1/2),
      Integrable (fun w => ρ w * clockRadialKernel x (profilePsi w)) μ ∧
      |G (fun j => ENNReal.ofReal (clockTest n x j)) -
        (∫ w, ρ w * clockRadialKernel x (profilePsi w) ∂μ)| ≤ C * lam ^ c)
    (hdisk : let E (z : ℂ) := extend G n z - ∫ w, (ρ w : ℂ) * clockRadialKernel z (profilePsi w) ∂μ
      AnalyticOnNhd ℂ E disk ∧ ∀ z ∈ disk, ‖E z‖ ≤ D)
    (transfer : FilterBound m) :
    |(∫ N, clockFilter m (fun x : ℝ => clockTest n x N) ∂ν) -
      (∫ w, profilePsi w ^ 2 * p w * clockFilterKernel m (profilePsi w) ∂μ)| ≤
      (C + D) * 8 ^ m * lam ^ (c / 2) := by
  let E (z : ℂ) := extend G n z - ∫ w, (ρ w : ℂ) * clockRadialKernel z (profilePsi w) ∂μ
  let e (x : ℝ) := (∫ N, coeff n q (clockTest n x) N ∂ν) -
    ∫ w, profilePsi w ^ (q + 2) * p w * clockRadialKernel x (profilePsi w) ∂μ
  have comparison (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
      E x = (e x : ℂ) ∧ |e x| ≤ C * lam ^ c := by
    obtain ⟨hnn, eg⟩ := real_eq G hG hn hx
    have ec := hcut (clockTest n x) hnn
    have em (w : Space) : (ρ w : ℂ) * clockRadialKernel (x : ℂ) (profilePsi w) =
        ((ρ w * clockRadialKernel x (profilePsi w) : ℝ) : ℂ) := by simp [clockRadialKernel]
    constructor
    · unfold E e
      rw [eg, ec, Complex.ofReal_sub]
      simp_rw [em]
      rw [integral_complex_ofReal, hρ]
    · have h := (hreal x hx).2
      rwa [ec, hρ] at h
  -- At zero the radial factor is one, giving the dominating density for differentiation.
  have hp := (hreal 0 ⟨le_rfl, by norm_num⟩).1
  simp only [hρ, clockRadialKernel, zero_mul, add_zero, inv_one, mul_one] at hp
  have heq := filter_eq hn hqm hi (by
    intro N
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/4)
      (by linarith : (1 : ℝ)/4 < n)] with x hx
    exact hfinite x hx N) p hp hk
  exact (congrArg abs heq.symm).trans_le
    (weighted hlam hC hD q m E e hdisk.1 hdisk.2 comparison transfer)

private def capPair (cap : Cap) (A : Finset Site) (v : Fin 2 → Site) : ℝ≥0 :=
  cap A (v 0) (v 1)

private def diagonal (L : ℕ) (β : ℝ≥0) (f : Finset Site → ℝ) (w : Space) : ℝ :=
  let θ : UnitAddTorus (Fin 6) := fun j => ((w j / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
  let u := normalizedMark L β θ
  (clusterInner L β u (fun A => ((finLift f A : ℝ) : ℂ) * u A)).re

private def traceDensity (L : ℕ) (β : ℝ≥0) {n : ℕ} (root : Fin n)
    (ha : ∀ i, a n i ≤ 2) (cap : Cap) (w : Space) : ℝ :=
  let f (A : Finset Site) :=
    (∑ v : Fin 2 → A, (capPair cap A (fun j => (v j).val) : ℝ)) / zetaReal L β ^ 2
  profilePsi w ^ n * diagonal L β f w *
    ∏ i ∈ Finset.univ.erase root, clockMarkWeight ⟨a n i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)

private lemma traceDensity_eq {n q : ℕ} (hsize : n = q + 2) (root : Fin n) (hroot : root.val = 0)
    (ha : ∀ i, a n i ≤ 2) (cap : Cap) :
    traceDensity L β root ha cap = fun w => profilePsi w ^ (q + 2) * diagonal L β
      (fun A => (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2) w := by
  have hf (A : Finset Site) : (∑ v : Fin 2 → A, (capPair cap A (fun j => (v j).val) : ℝ)) =
      ∑ x ∈ A, ∑ y ∈ A, (cap A x y : ℝ) := by
    trans ∑ v : A × A, (cap A v.1 v.2 : ℝ)
    · exact Fintype.sum_equiv (finTwoArrowEquiv A) _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type]
    trans ∑ x : A, ∑ y ∈ A, (cap A x y : ℝ)
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort A (fun y => (cap A x y : ℝ))
    exact Finset.sum_coe_sort A (fun x => ∑ y ∈ A, (cap A x y : ℝ))
  funext w
  have hw : (∏ i ∈ Finset.univ.erase root,
      clockMarkWeight ⟨a n i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext (h.trans hroot.symm))
    simp [a, hne, clockMarkWeight]
  unfold traceDensity
  simp only [hf, hw, mul_one, hsize]

private def middleGap {n : ℕ} (h : 3 < n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => ⟨3, h⟩, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem middleGap_unmarked {k : ℕ} (h : 6 < 2 * k) :
    let g := ContactGraph.cycle k
    let pos := middleGap (n := 2 * k) (by omega)
    (∀ i, g.odd (pos i) = true ∧ a (2 * k) (pos i) = 0) ∧
    (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a (2 * k) j = 0) ∧
    (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) := by
  refine ⟨fun _ => ⟨?_, rfl⟩, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  · change ((3 : ℕ) % 2 == 1) = true
    decide
  · intro i e j he
    have hj := Auxiliary685.near_three h e j he
    exact ite_eq_right (by omega)

end
end Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartB

end Z6
