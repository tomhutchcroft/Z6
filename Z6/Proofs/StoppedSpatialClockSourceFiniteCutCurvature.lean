module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquationAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.StoppedClockScalarSourcesProfile
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import all Z6.Proofs.ClockGeometricFiniteCut
import all Z6.Proofs.ExteriorDeficitByRootExposure
import all Z6.Proofs.EntryInitialMarginsAndPathsAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# From the labelled finite cut to spatial curvature

The auxiliary module switches a weighted cut with the two marks retained. Here we evaluate the
tested exposure and the untested cycles against that same positive measure. A path moment bound
justifies the signed integrals. The finite cut then holds as an identity of functions of the
physical frequency, so we can differentiate it without differentiating the source integral. The
radial identity is a separate telescoping sum.
-/
public section
open Filter MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary752
noncomputable section
open Classical Set
open Auxiliary170 (edgeWeight)
open Auxiliary574 (Shape tupleEvent rootFactor shapes)
variable {d L : ℕ} {β : ℝ≥0}
private abbrev Space := EuclideanSpace ℝ (Fin 6)
private abbrev Part := ℂ →L[ℝ] ℝ

private abbrev graph (n : ℕ) : ContactGraph := ⟨n,n,fun i => (i,finRotate n i),fun i => i.val % 2 == 1,true⟩
private abbrev a (d : ℕ) := markVector [(0 : Fin (d+3)),Fin.last (d+2)]
private lemma a0 (d : ℕ) : a d 0 = 1 := by simp [a,markVector]
private lemma a1 (d : ℕ) : a d (Fin.last (d+2)) = 1 := by simp [a,markVector]
private abbrev V (d : ℕ) := (i : Fin (d+3)) → Fin (a d i) → Site
private def verts (d : ℕ) : Site × Site ≃ V d where
  toFun t i _ := if i = 0 then t.1 else t.2
  invFun v := (v 0 ⟨0,by rw [a0]; decide⟩,v (Fin.last _) ⟨0,by rw [a1]; decide⟩)
  left_inv t := by simp
  right_inv v := by
    funext i j
    by_cases h : i = 0
    · subst i; simp only [ite_true]; congr 1; exact Fin.ext (by have := a0 d; omega)
    simp only [ite_eq_right h]
    by_cases e : i = Fin.last (d+2)
    · subst i; congr 1; exact Fin.ext (by have := a1 d; omega)
    have : a d i = 0 := List.count_eq_zero.mpr (by simp [h,e])
    exact (Nat.not_lt_zero _ (j.isLt.trans_le this.le)).elim
private def atom (k : Space) (l : Part) (x : Site) := ENNReal.ofReal (l (F16.latticePhase k x))
private def test (hd : 3 ≤ d) (t : ℕ → ℝ) (k : Space) (l : Part) : LabelledTest (graph (d+3)) (a d) :=
  fun η _ ℓ v => ENNReal.ofReal (l ((t (pivotalDist (η ⟨3,by change 3 < d+3; omega⟩)
    (ℓ ((finRotate (d+3)).symm ⟨3,by omega⟩)).2 (ℓ ⟨3,by change 3 < d+3; omega⟩).1) : ℂ) *
    ∑ s : Fin (a d 0), ∑ r : Fin (a d (Fin.last _)), F16.latticePhase k (v (Fin.last _) r - v 0 s)))
private def E (L : ℕ) (D : Fin (d+3) → Shape) (ℓ : Fin (d+3) → EL) :=
  ∏ i, edgeWeight L (D i) (D (finRotate _ i)) (ℓ i)
private lemma vertex (hd : 3 ≤ d) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (k : Space) (l : Part)
    (D : Fin (d+3) → Shape) (ω : Z6.Bond → Bool) :
    labelledWeight L (graph (d+3)) (a d) (test hd t k l) (fun _ => ω) D =
    (∑' ℓ : Fin (d+3) → EL, E L D ℓ * ENNReal.ofReal (t (pivotalDist ω
      (ℓ ⟨2,by omega⟩).2 (ℓ ⟨3,by omega⟩).1))) * marks (atom k l) (D 0) (D (Fin.last _)) := by
  unfold labelledWeight
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  rw [← (verts d).tsum_eq,tsum_prod']
  have rot : (finRotate (d+3)).symm ⟨3,by omega⟩ = ⟨2,by omega⟩ :=
    (Equiv.symm_apply_eq _).mpr (Auxiliary574.rot (⟨2,by omega⟩ : Fin (d+2))).symm
  have hv (x y) : (∀ i s, verts d (x,y) i s ∈ D i) ↔ x ∈ D 0 ∧ y ∈ D (Fin.last _) := by
    refine ⟨fun h => ⟨h 0 ⟨0,by rw [a0]; decide⟩,by simpa [verts] using h (Fin.last _) ⟨0,by rw [a1]; decide⟩⟩,?_⟩
    rintro ⟨hx,hy⟩ i s
    by_cases h : i = 0
    · subst i; exact hx
    by_cases e : i = Fin.last (d+2)
    · subst i; simpa [verts] using hy
    have : a d i = 0 := List.count_eq_zero.mpr (by simp [h,e])
    exact (Nat.not_lt_zero _ (s.isLt.trans_le this.le)).elim
  have : Unique (Fin (a d 0)) := by rw [a0]; infer_instance
  have : Unique (Fin (a d (Fin.last _))) := by rw [a1]; infer_instance
  simp only [Fintype.prod_ite_zero,Finset.prod_const_one,hv,test,rot,Fintype.sum_unique]
  rw [tsum_eq_sum (s := D 0) (fun x hx => by simp [hx]),marks,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [tsum_eq_sum (s := D (Fin.last _)) (fun y hy => by simp [hy]),Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [hx,hy,and_self,ite_true,mul_one,← Complex.real_smul,map_smul,smul_eq_mul,
    ENNReal.ofReal_mul (ht _),mul_assoc]
  simp [atom,verts,E,edgeWeight,Fintype.prod_ite_zero]

private lemma factor (L : ℕ) (A B : Shape) (X : PathT d) (x y z : EL) (p : Lab d) :
    E L (pack A B X) (Fin.cons x (Fin.snoc (Fin.snoc (edges p) z) y)) =
    edgeWeight L A (X 0) x * edgeWeight L B A y * edgeWeight L (X (Fin.last d)) B z *
      (if fits X p then rate L p else 0) := by
  rw [← path_edges,E,Fin.prod_univ_castSucc,finRotate_last]
  simp only [Auxiliary574.rot]
  rw [Fin.prod_univ_succ]
  simp only [pack,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,
    ← Fin.succ_castSucc,← Fin.succ_last,Fin.snoc_apply_zero]
  rw [Fin.prod_univ_castSucc]
  simp only [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]; ac_rfl
private lemma cutEdges (hd : 3 ≤ d) (w : ℕ → ℝ≥0∞) (A B : Shape) (X : PathT d) (ω : Bond → Bool) :
    (∑' ℓ, E L (pack A B X) ℓ * w (pivotalDist ω (ℓ ⟨2,by omega⟩).2 (ℓ ⟨3,by omega⟩).1)) =
      inside L w X ω * links L A B X := by
  rw [link_prod,Auxiliary45.mergeRate_symm L A B,← Auxiliary682.middle,← Auxiliary682.middle,← Auxiliary682.middle,
    ← (Fin.consEquiv (fun _ : Fin (d+3) => EL)).tsum_eq,tsum_prod']
  simp only [← mul_assoc,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  conv_rhs => enter [1,y]; rw [tsum_comm]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← (Fin.snocEquiv (fun _ : Fin (d+2) => EL)).tsum_eq,tsum_prod']
  refine tsum_congr fun y => ?_
  rw [← (Fin.snocEquiv (fun _ : Fin (d+1) => EL)).tsum_eq,tsum_prod']
  refine tsum_congr fun z => ?_
  rw [labels]
  simp only [inside,← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [Fin.consEquiv_apply,Fin.snocEquiv_apply,factor,mid,dite_eq_left hd]
  have h (i : Fin d) : (Fin.cons x (Fin.snoc (Fin.snoc (edges p) z) y) : Fin (d+3) → EL) i.castSucc.castSucc.succ = edges p i := by simp only [Fin.cons_succ,Fin.snoc_castSucc]
  rw [show (⟨2,by omega⟩ : Fin (d+3)) = (first hd).castSucc.castSucc.succ from rfl,
    show (⟨3,by omega⟩ : Fin (d+3)) = (second hd).castSucc.castSucc.succ from rfl,h,h]
  unfold edges; ac_rfl

private lemma exposed (hd : 3 ≤ d) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (k : Space) (l : Part) :
    exposureG L β (graph (d+3)) 0 (a d) (test hd t k l) =
    (raw L β d (fun n => ENNReal.ofReal (t n)) (atom k l)).toReal / cycleUnitU L β (d+3) := by
  let w n := ENNReal.ofReal (t n)
  let term (A B : Shape) (X : PathT d) (ω : Bond → Bool) :=
    (tupleEvent (pack A B X)).indicator (inside L w X) ω *
      links L A B X * marks (atom k l) A B * rootFactor 0 A
  have hi (X : PathT d) : Measurable (inside L w X) :=
    Measurable.tsum fun p => (mid_meas p w).const_mul _
  have hm (A B X) : Measurable (term A B X) :=
    ((((hi X).indicator (Auxiliary574.tupleEvent_meas _)).mul_const _).mul_const _).mul_const _
  have hs : (∑ i, a d i) = 2 := by
    have he (i) : a d i = (if i = 0 then 1 else 0) + (if i = Fin.last (d+2) then 1 else 0) := by
      simp only [a,markVector,List.count_cons,List.count_nil,beq_iff_eq]; split_ifs <;> omega
    simp [he,Finset.sum_add_distrib]
  unfold exposureG exposureUnit
  rw [hs]; norm_num
  congr 2
  let g (ω) := ∑' A, ∑' B, ∑' X, term A B X ω
  have hg : Measurable g := Measurable.tsum fun A => Measurable.tsum fun B => Measurable.tsum (hm A B)
  trans ∫⁻ ω : Option (Fin (d+3)) → Bond → Bool, g (ω none) ∂Measure.pi fun _ => percolationMeasure L β
  · unfold exposureSum
    refine lintegral_congr fun ω => ?_
    rw [pack_sum]
    refine tsum_congr fun A => tsum_congr fun B => tsum_congr fun X => ?_
    rw [vertex hd t ht k l,cutEdges hd w]
    simp only [term,tupleEvent,mem_ofPred_eq,rootFactor,indicator_apply,Finset.mem_coe,pack,
      Fin.cons_zero,← Fin.succ_last,Fin.cons_succ,div_eq_mul_inv,ite_and]
    split_ifs <;> simp
  rw [(measurePreserving_eval (fun _ : Option (Fin (d+3)) => percolationMeasure L β) none).lintegral_comp hg]
  unfold g raw
  rw [lintegral_tsum fun A => (Measurable.tsum fun B => Measurable.tsum (hm A B)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_tsum fun B => (Measurable.tsum (hm A B)).aemeasurable]
  refine tsum_congr fun B => ?_
  rw [lintegral_tsum fun X => (hm A B X).aemeasurable]
  refine tsum_congr fun X => ?_
  have h := (hi X).indicator (Auxiliary574.tupleEvent_meas (pack A B X))
  unfold term
  rw [lintegral_mul_const _ ((h.mul_const _).mul_const _),lintegral_mul_const _ (h.mul_const _),
    lintegral_mul_const _ h]

private abbrev Row (d : ℕ) := Fin (d+3) → Shape
private def W (L : ℕ) (β : ℝ≥0) (D : Row d) := Auxiliary545.m L β 0 D * Auxiliary545.w L (D (Fin.rev 0)) (D 0)
private lemma uncut (d : ℕ) (f : Site → ℝ≥0∞) :
    raw L β d (fun _ => 1) f = ∑' D : Row d, ENNReal.ofReal (W L β D) * marks f (D 0) (D 1) := by
  rw [plain,Auxiliary574.anchored]; refine tsum_congr fun D => ?_
  have hf (X Y : Shape) : mergeRate L X Y ≠ ⊤ := by
    have h := Auxiliary574.mergeRate_le_encard L X Y
    rw [encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe] at h
    exact (h.trans_lt (by simp)).ne
  have hr : Auxiliary155.siteWeight (D 0) 0 ≠ ⊤ := by
    unfold Auxiliary155.siteWeight; split
    · rename_i h; exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (Finset.card_pos.mpr ⟨_,h⟩).ne')
    simp
  have hp : pathWeight L D ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => hf _ _
  rw [tuple_eq,W,Auxiliary545.w,ENNReal.ofReal_mul (Auxiliary545.mn ..),ENNReal.ofReal_toReal (hf _ _),
    Auxiliary545.m,measureReal_def,← ENNReal.toReal_mul,← ENNReal.toReal_mul,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) hr) hp),
    cycleWeight,← Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.rev (0 : Fin (d+3)))),pathWeight,Fin.rev_zero,finRotate_last]
  simp only [rootFactor,indicator_apply,Finset.mem_coe,Auxiliary155.siteWeight,shapes]; ac_rfl
-- Closing a path adds one contact, two marks and a quadratic displacement.
private lemma finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) :
    raw L β d (fun _ => 1) Auxiliary896.cost ≠ ⊤ := by
  obtain ⟨r,hr,hf⟩ := Auxiliary565.paths hL (show (0:ℝ)<1 by norm_num) hβ (d+2)
  let c := 1 + 24 * (L:ℝ)^2
  have hc : 0 ≤ c := by unfold c; positivity
  have hs := ((hr.mom 5).choose_spec (β:ℝ) (by simp)).1.mul_right c
  simp only [Auxiliary565.mass,Real.toNNReal_coe] at hs
  rw [uncut]
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun D => ENNReal.ofReal (Auxiliary545.m L β 0 D * r D ^ 5 * c)) ?_) ?_)
  · intro D
    have hn := hr.nn D
    have hm := Auxiliary545.mn L β 0 D
    by_cases h : Auxiliary545.m L β 0 D = 0
    · simp [W,h]
    have h' : Auxiliary565.mass L D β ≠ 0 := by simpa [Auxiliary565.mass]
    have ha := hf 0 D β h'
    have hb := hf 1 D β h'
    have hw : Auxiliary545.w L (D (Fin.rev 0)) (D 0) ≤ r D :=
      (le_abs_self _).trans (by simpa using (Auxiliary545.wl hL _ _).trans (hf (Fin.rev 0) D β h').1)
    have he : marks Auxiliary896.cost (D 0) (D 1) ≤ ENNReal.ofReal (r D * (r D * (c * r D^2))) := by
      refine le_trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        Auxiliary565.wave_cost (L:=L) (y-x) (hr.big D β h') (by linarith [norm_sub_le y x,ha.2 x hx,hb.2 y hy])) ?_
      simp only [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul hn]
      gcongr
      · exact_mod_cast ENNReal.ofReal_le_ofReal ha.1
      · exact_mod_cast ENNReal.ofReal_le_ofReal hb.1
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw hm)) he).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun D => by have := hr.nn D; have := Auxiliary545.mn L β 0 D; positivity) hs]
  exact ENNReal.ofReal_lt_top
private lemma phase (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) (k : Space) (l : Part) :
    (raw L β d (fun _ => 1) (atom k l)).toReal - (raw L β d (fun _ => 1) (atom k (-l))).toReal =
    l (phasedCycleSum L β (d+3) 1 k) := by
  let F (l : Part) (D : Row d) := ENNReal.ofReal (W L β D) * marks (atom k l) (D 0) (D 1)
  have ht (l : Part) : ∑' D, F l D ≠ ⊤ := by
    apply ne_of_lt; apply lt_of_le_of_lt _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (finite hL hβ d)) (a := ENNReal.ofReal ‖l‖))
    rw [uncut,← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun D => ?_
    rw [mul_left_comm]; refine mul_le_mul_right ?_ _
    simp only [marks,Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have he := l.le_opNorm (F16.latticePhase k (y-x))
    rw [norm_phase,mul_one] at he
    exact (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans he)).trans (le_mul_of_one_le_right' (show 1 ≤ Auxiliary896.cost _ from le_self_add))
  have he (l : Part) : HasSum (fun D => (F l D).toReal) (raw L β d (fun _ => 1) (atom k l)).toReal := by
    rw [uncut,ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (ht l))]; exact (ENNReal.summable_toReal (ht l)).hasSum
  have hs := (Auxiliary545.bracket (Auxiliary545.closeSum (n:=d+1) hL hβ k)).2
  rw [Auxiliary545.cbr hβ] at hs
  refine ((he l).sub (he (-l))).unique ((hs.mapL l).congr_fun ?_)
  intro D
  have hw : 0 ≤ W L β D := mul_nonneg (Auxiliary545.mn ..) ENNReal.toReal_nonneg
  simp only [F,ENNReal.toReal_mul,ENNReal.toReal_ofReal hw,marks,atom,
    ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),ENNReal.toReal_ofReal',
    neg_apply,← mul_sub,← Finset.sum_sub_distrib,max_zero_sub_max_neg_zero_eq_self]
  simp only [Auxiliary545.term,Auxiliary545.close,Auxiliary545.V,fourierVolume,← Complex.real_smul,map_smul,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,map_sum,phase_sub,W,Auxiliary545.last,mul_assoc]
  rw [Finset.sum_comm (s:=D 0)]
private abbrev Pt := ℕ × ℕ × Site
private def coeff (n : ℝ) (d : ℕ) (t : ℕ → ℝ) (m : ℕ) :=
  (n^d)⁻¹ * ∑ D ∈ (Finset.range m).powersetCard d, t (if 3 ≤ d then (Auxiliary650.gapSet m D 2).card else 0)
private abbrev Φ (L : ℕ) (β : ℝ≥0) (t : ℕ → ℝ) := clockPhasedSource L β (fun m => (t m : ℂ))
private abbrev osc (k : Space) (t : ℕ → ℝ) (p : Pt) := F16.latticePhase k p.2.2 * (t p.1 : ℂ)
-- Project the Fourier integral onto a real linear functional before taking positive parts.
private lemma law (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hu : 0 < cycleUnitU L β 3) (d : ℕ) (t : ℕ → ℝ)
    (ht : ∀ m, 0 ≤ t m) (ht' : ∀ m, t m ≤ 1) (k : Space) :
    let b := coeff (clockScale L β) d t
    Integrable (osc k b) (F18.sourceLaw L β) ∧
    Integrable (fun p : Pt => ‖latticeEuclid p.2.2‖ ^ 2 * ‖(b p.1 : ℂ)‖) (F18.sourceLaw L β) ∧
    ∀ l : Part, l (Φ L β b k) = ((raw L β d (fun m => ENNReal.ofReal (t m)) (atom k l)).toReal -
      (raw L β d (fun m => ENNReal.ofReal (t m)) (atom k (-l))).toReal) / cycleUnitU L β (d+3) := by
  intro b
  let n := clockScale L β
  let w m := ENNReal.ofReal (t m)
  have hs := Auxiliary631.switchingFactor_pos hL hb
  have hU : cycleUnitU L β (d+3) = n ^ d * switchingFactor L β ^ d * cycleUnitU L β 3 := by
    rw [← mul_pow,show n * switchingFactor L β = flowG L β * chiReal L β from div_mul_cancel₀ _ hs.ne']
    simp only [cycleUnitU,pow_add]; ring
  have hnn (m) : 0 ≤ b m := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ht _)
  have he (m) : ENNReal.ofReal (b m) = ENNReal.ofReal (n^d)⁻¹ * total d w m := by
    unfold b
    rw [coeff,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun _ _ => ht _)]
    rfl
  have hf : src L β (total d (fun _ => 1)) Auxiliary896.cost ≠ ⊤ := by
    intro e
    have h := raw_src hL hb hβ d (fun _ => 1) Auxiliary896.cost
    rw [e,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hs d)).ne'] at h
    exact ENNReal.mul_ne_top (finite hL hβ d) ENNReal.ofReal_ne_top h
  have hfin : (∫⁻ p : Pt, ENNReal.ofReal (b p.1) * Auxiliary896.cost p.2.2 ∂F18.sourceLaw L β) < ⊤ := by
    simp only [he,mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono fun p => ?_) (lt_top_iff_ne_top.mpr hf))
    exact mul_le_mul_left (Finset.sum_le_sum fun _ _ => ENNReal.ofReal_le_one.mpr (ht' _)) _
  have hi : Integrable (osc k b) (F18.sourceLaw L β) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono fun p => ?_) hfin⟩
    rw [← ofReal_norm,osc,norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnn _)]
    exact le_mul_of_one_le_right' le_self_add
  refine ⟨hi,⟨(measurable_of_countable _).aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono fun p => ?_) hfin⟩,?_⟩
  · simp only [eNorm_mul,eNorm_pow,eNorm_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnn _)]
    rw [← ofReal_norm (b p.1),Real.norm_eq_abs,abs_of_nonneg (hnn _),mul_comm]
    exact mul_le_mul_right le_add_self _
  have hv (l : Part) : (∫⁻ p : Pt, ENNReal.ofReal (l (osc k b p)) ∂F18.sourceLaw L β).toReal =
      (raw L β d w (atom k l)).toReal / cycleUnitU L β (d+3) := by
    have e := congrArg ENNReal.toReal (raw_src hL hb hβ d w (atom k l))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at e
    simp only [osc,mul_comm _ ((b _):ℂ),← Complex.real_smul,map_smul,smul_eq_mul,ENNReal.ofReal_mul (hnn _),he,mul_assoc,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (n^d)⁻¹)]
    change _ * (src L β (total d w) (atom k l)).toReal = _
    rw [hU,← mul_div_cancel_left₀ ((n^d)⁻¹ * _) (pow_ne_zero d hs.ne'),← mul_assoc,mul_comm _ ((n^d)⁻¹)]
    rw [mul_assoc,← e]; ring_nf
  intro l
  change l (∫ p, osc k b p ∂F18.sourceLaw L β) = _
  rw [← l.integral_comp_comm hi,integral_eq_lintegral_pos_part_sub_lintegral_neg_part (l.integrable_comp hi),hv l,sub_div]
  exact congrArg (_ - ·) (hv (-l))

private def Good (x : ℝ) (f : Space → ℂ) (s e : ℝ) :=
  ContDiffAt ℝ 2 f 0 ∧ ‖-Laplacian.laplacian f 0 / (x:ℂ) - (s:ℂ)‖ ≤ e
private lemma Good.add {x s t e a : ℝ} {f g} (hf : Good x f s e) (hg : Good x g t a) :
    Good x (f + g) (s+t) (e+a) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [hf.1.laplacian_add hg.1,neg_add,add_div,Complex.ofReal_add,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add hf.2 hg.2)
private lemma Good.mul {x s e z : ℝ} {f} (hf : Good x f s e) (hz : z ∈ Icc (0:ℝ) (1/2)) (i : ℕ) :
    Good x ((-z)^i • f) ((-z)^i*s) e := by
  refine ⟨hf.1.const_smul ((-z)^i),?_⟩
  rw [InnerProductSpace.laplacian_smul _ hf.1,Complex.real_smul,← mul_neg,mul_div_assoc,
    Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_neg,abs_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz.1 (by linarith [hz.2]))).trans hf.2
-- Conjugation reverses frequency and preserves every second directional derivative at zero.
private lemma line_symm (f : Space → ℂ) (v : Space) (he : ∀ k, conj (f k) = f (-k)) :
    iteratedDeriv 2 (fun u : ℝ => conj (f (0 + u • v))) 0 =
    iteratedDeriv 2 (fun u : ℝ => f (0 + u • v)) 0 := by
  simp only [he,zero_add]
  simpa only [neg_smul,neg_zero,neg_sq,one_pow,one_smul] using
    iteratedDeriv_comp_neg 2 (fun u : ℝ => f (u • v)) 0
private lemma lap_lines_conj (f : Space → ℂ) (h : ContDiffAt ℝ 2 f 0) (he : ∀ k, conj (f k) = f (-k))
    (hc : ContDiffAt ℝ 2 (fun k => conj (f k)) 0) :
    Laplacian.laplacian (fun k => conj (f k)) 0 = Laplacian.laplacian f 0 := by
  rw [Auxiliary861.laplacian_eq_sum_lines _ _ hc,Auxiliary861.laplacian_eq_sum_lines _ _ h]
  exact Finset.sum_congr rfl fun _ _ => line_symm f _ he
private lemma hermitian (f : Space → ℂ) (h : ContDiffAt ℝ 2 f 0) (he : ∀ k, conj (f k) = f (-k)) :
    ((Laplacian.laplacian f 0).re : ℂ) = Laplacian.laplacian f 0 := by
  apply Complex.conj_eq_iff_re.mp
  let l := Complex.conjCLE.toContinuousLinearMap
  have hl : ContDiffAt ℝ 2 (l ∘ f) 0 := l.contDiff.contDiffAt.comp _ h
  exact (h.laplacian_CLM_comp_left (l := l)).symm.trans (lap_lines_conj f h he hl)
private lemma real_lap (t : ℕ → ℝ) (h : ContDiffAt ℝ 2 (Φ L β t) 0) :
    ((Laplacian.laplacian (Φ L β t) 0).re : ℂ) = Laplacian.laplacian (Φ L β t) 0 := by
  apply hermitian _ h; intro k
  simp [Φ,clockPhasedSource,← integral_conj,← Complex.exp_conj,inner_neg_left]
private abbrev poly (n : ℝ) (d : ℕ) := coeff n d (fun _ => 1)
private lemma polynomial (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hu : 0 < cycleUnitU L β 3) (d : ℕ) (s e : ℝ)
    (hd : ContDiffAt ℝ 2 (phasedCycleSum L β (d+3) 1) 0)
    (ha : |spatialCycleCoeff L β (d+3) 1 - s| ≤ e) :
    Good (xiSqReal L β) (Φ L β (poly (clockScale L β) d)) s e := by
  have he : Φ L β (poly (clockScale L β) d) = (cycleUnitU L β (d+3))⁻¹ • phasedCycleSum L β (d+3) 1 := by
    funext k
    have h (l : Part) := (law hL hb hβ hn hu d (fun _ => 1) (by simp) (by simp) k).2.2 l
    simp only [ENNReal.ofReal_one,phase hL hβ,div_eq_inv_mul] at h
    simp only [← smul_eq_mul,← map_smul] at h
    exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)
  have hc : ContDiffAt ℝ 2 (Φ L β (poly (clockScale L β) d)) 0 := he.symm ▸ hd.const_smul (cycleUnitU L β (d+3))⁻¹
  refine ⟨hc,?_⟩
  rw [← real_lap _ hc,he,InnerProductSpace.laplacian_smul _ hd,Complex.smul_re,smul_eq_mul,
    ← Complex.ofReal_neg,← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold spatialCycleCoeff at ha
  simpa only [div_eq_mul_inv,mul_inv,neg_mul,mul_assoc,mul_comm,mul_left_comm,mul_neg] using ha

-- Keep the cycle length explicit so the even rank can be rewritten before unfolding the test.
private def gen (L : ℕ) (β : ℝ≥0) (m : ℕ) (h : 3 < m) (t : ℕ → ℝ) (k : Space) : ℂ :=
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨m-1,by omega⟩
  let p : Fin m := ⟨3,h⟩
  let a := markVector [i,j]
  let value (l : Part) := exposureG L β (graph m) i a fun η _ ℓ v =>
    ENNReal.ofReal (l ((t (pivotalDist (η p) (ℓ ((finRotate m).symm p)).2 (ℓ p).1) : ℂ) *
      ∑ s : Fin (a i), ∑ r : Fin (a j), F16.latticePhase k (v j r - v i s)))
  ((value Complex.reCLM - value (-Complex.reCLM) : ℝ) : ℂ) +
    Complex.I * ((value Complex.imCLM - value (-Complex.imCLM) : ℝ) : ℂ)
private lemma tested (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hu : 0 < cycleUnitU L β 3) (hd : 3 ≤ d) (m) (hm : 3 < m)
    (he : m = d+3) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1) :
    gen L β m hm t = Φ L β (coeff (clockScale L β) d t) := by
  subst m; funext k
  let v (l : Part) := exposureG L β (graph (d+3)) 0 (a d) (test hd t k l)
  have h (l : Part) : v l - v (-l) = l (Φ L β (coeff (clockScale L β) d t) k) := by
    unfold v; rw [exposed hd t ht,exposed hd t ht,(law hL hb hβ hn hu d t ht ht' k).2.2,sub_div]
  change ((v Complex.reCLM - v (-Complex.reCLM) : ℝ) : ℂ) +
    Complex.I * ((v Complex.imCLM - v (-Complex.imCLM) : ℝ) : ℂ) = _
  rw [h,h,mul_comm Complex.I]; exact Complex.re_add_im _

private def kernel (m : ℕ) (z r : ℝ) := (r ^ (m-2) + r ^ m) * clockRadialKernel z r
private def S (m : ℕ) (z : ℝ) := 2 * ∫ r, kernel m z r ∂clockRadialMeasure
private lemma radial (z : ℝ) (hz : 0 ≤ z)
    (hi : ∀ i, Integrable (kernel (i+3) 0) clockRadialMeasure)
    (hj : ∀ i, Integrable (kernel (i+3) z) clockRadialMeasure) (d : ℕ) :
    (∑ i ∈ Finset.range d, (-z)^i * S (i+3) 0) + (-z)^d * S (d+3) z = S 3 z := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : S (d+3) z = S (d+3) 0 + (-z) * S (d+1+3) z := by
      unfold S; rw [mul_left_comm (-z),← mul_add,← integral_const_mul (-z),
        ← integral_add (hi d) ((hj (d+1)).const_mul _)]
      congr 1; apply integral_congr_ae
      have ha : ∀ᵐ r ∂clockRadialMeasure, r ∈ Ioo (0:ℝ) 1 :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [ha] with r hr
      have h0 := hr.1
      simp only [kernel,clockRadialKernel,show d+3-2 = d+1 by omega,show d+1+3-2 = d+2 by omega,
        pow_add,zero_mul,add_zero,inv_one,mul_one,RCLike.ofReal_real_eq_id,id_eq]
      field_simp; ring
    rw [Finset.sum_range_succ,pow_succ,← ih,h]; ring
private lemma combine {x z e : ℝ} {f : ℕ → Space → ℂ} (hz : z ∈ Icc (0:ℝ) (1/2)) (d : ℕ)
    (h : ∀ i < d, Good x (f i) (S (i+3) 0) e) :
    Good x (∑ i ∈ Finset.range d, (-z)^i • f i) (∑ i ∈ Finset.range d, (-z)^i * S (i+3) 0) (d*e) := by
  induction d with
  | zero => simp [Good,Pi.zero_def,contDiffAt_const]
  | succ d ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih fun i hi => h i (by omega)).add ((h d (by omega)).mul hz d)

private lemma cut_eq (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hu : 0 < cycleUnitU L β 3) (d : ℕ) (z : ℝ)
    (ht : ∀ i, 0 ≤ clockTest (clockScale L β) z i) (ht' : ∀ i, clockTest (clockScale L β) z i ≤ 1)
    (hcut : ∀ m, clockTest (clockScale L β) z m =
      (∑ i ∈ Finset.range d, (-z)^i * poly (clockScale L β) i m) +
      (-z)^d * coeff (clockScale L β) d (clockTest (clockScale L β) z) m) :
    clockPhasedSource L β (clockTest (clockScale L β) (z:ℂ)) =
      (∑ i ∈ Finset.range d, (-z)^i • Φ L β (poly (clockScale L β) i)) +
      (-z)^d • Φ L β (coeff (clockScale L β) d (clockTest (clockScale L β) z)) := by
  funext k
  let n := clockScale L β
  let g (i : ℕ) := osc k (poly n i)
  let r := osc k (coeff n d (clockTest n z))
  have hg (i) (_ : i ∈ Finset.range d) : Integrable (fun p => (-z)^i • g i p) (F18.sourceLaw L β) :=
    ((law hL hb hβ hn hu i (fun _ => 1) (by simp) (by simp) k).1).smul ((-z)^i)
  have hr : Integrable (fun p => (-z)^d • r p) (F18.sourceLaw L β) :=
    ((law hL hb hβ hn hu d (clockTest n z) ht ht' k).1).smul ((-z)^d)
  trans ∫ p, (∑ i ∈ Finset.range d, (-z)^i • g i p) + (-z)^d • r p ∂F18.sourceLaw L β
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have htest : clockTest n (z:ℂ) p.1 = Complex.ofReal (clockTest n z p.1) := by simp [clockTest]
    change F16.latticePhase k p.2.2 * clockTest n (z:ℂ) p.1 = _
    rw [htest]; unfold n; rw [hcut]
    simp only [g,r,n,osc,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
      mul_add,Finset.mul_sum,mul_left_comm]
  rw [integral_add (integrable_finsetSum _ hg) hr,integral_finsetSum _ hg]
  simp only [integral_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]; rfl

private lemma moment (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hu : 0 < cycleUnitU L β 3) (z : ℝ)
    (ht : ∀ i, 0 ≤ clockTest (clockScale L β) z i) (ht' : ∀ i, clockTest (clockScale L β) z i ≤ 1) :
    Integrable (fun p : Pt => ‖latticeEuclid p.2.2‖ ^ 2 * ‖clockTest (clockScale L β) (z:ℂ) p.1‖)
      (F18.sourceLaw L β) := by
  have h := (law hL hb hβ hn hu 0 (fun _ => 1) (by simp) (by simp) 0).2.1
  simp [coeff] at h
  refine h.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have e : clockTest (clockScale L β) (z:ℂ) p.1 = Complex.ofReal (clockTest (clockScale L β) z p.1) := by simp [clockTest]
  rw [norm_mul,norm_norm,e,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (ht _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (ht' _)

private lemma finish (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 1 ≤ clockScale L β) (hu : 0 < cycleUnitU L β 3) (hd : 3 ≤ d) (m) (hm : 3 < m)
    (he : m = d+3) (z : ℝ) (hz : z ∈ Icc (0:ℝ) (1/2)) (e a : ℝ)
    (hp : ∀ i < d, Good (xiSqReal L β) (Φ L β (poly (clockScale L β) i)) (S (i+3) 0) e)
    (hg : Good (xiSqReal L β) (gen L β m hm (clockTest (clockScale L β) z)) (S (d+3) z) a)
    (hcut : ∀ N, let n := clockScale L β
      clockTest n z N = (∑ i ∈ Finset.range d, (-z)^i * (n^i)⁻¹ * (N.choose i : ℝ)) +
        (-z)^d * ((n^d)⁻¹ * ∑ D ∈ (Finset.range N).powersetCard d, clockTest n z (Auxiliary650.gapSet N D 2).card)) :
    let test := clockTest (clockScale L β) (z:ℂ)
    Integrable (fun p : Pt => ‖latticeEuclid p.2.2‖ ^ 2 * ‖test p.1‖) (F18.sourceLaw L β) ∧
    Good (xiSqReal L β) (clockPhasedSource L β test)
      ((∑ i ∈ Finset.range d, (-z)^i * S (i+3) 0) + (-z)^d * S (d+3) z) (d*e+a) := by
  have hn' := zero_lt_one.trans_le hn
  have h : 0 ≤ 1 - z / clockScale L β :=
    sub_nonneg.mpr ((div_le_one hn').mpr (by linarith [hz.2]))
  have ht (i) : 0 ≤ clockTest (clockScale L β) z i := pow_nonneg h _
  have ht' (i) : clockTest (clockScale L β) z i ≤ 1 :=
    pow_le_one₀ h (sub_le_self _ (div_nonneg hz.1 hn'.le))
  refine ⟨moment hL hb hβ hn' hu z ht ht',?_⟩
  rw [tested hL hb hβ hn' hu hd m hm he _ ht ht'] at hg
  rw [cut_eq hL hb hβ hn' hu d z ht ht' (fun N => ?_)]
  · exact (combine hz d hp).add (hg.mul hz d)
  · simpa [poly,coeff,hd,Finset.card_powersetCard,mul_assoc] using hcut N

end
end Auxiliary752
open UnitAddTorus
open scoped RealInnerProductSpace
open Auxiliary752

end Z6
