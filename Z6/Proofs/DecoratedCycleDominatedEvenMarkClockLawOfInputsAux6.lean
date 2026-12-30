module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux5

/-! # The tested two-contact comparison -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB.PathComparison
open Auxiliary93
variable {L : ℕ} {β : ℝ≥0}

private abbrev g := ContactGraph.path 2 false
private abbrev a : Fin 3 → ℕ := ![1,0,1]
private abbrev Labels := (i : Fin 3) → Fin (a i) → Site
private abbrev Label := Site × Site
private def ends : Labels ≃ Label where
  toFun v := (v 0 ⟨0, by decide⟩, v 2 ⟨0, by decide⟩)
  invFun p i _ := if i = 0 then p.1 else p.2
  left_inv v := by
    funext i j
    fin_cases i
    · exact congrArg (v 0) (Subsingleton.elim (α := Fin 1) _ _)
    · exact Fin.elim0 j
    · exact congrArg (v 2) (Subsingleton.elim (α := Fin 1) _ _)
  right_inv p := rfl

private noncomputable def test (t : Test) (p : Label → ℝ≥0∞) : LabelledTest g a :=
  fun η A ℓ v => t (η (1 : Fin 3)) (A (1 : Fin 3)) (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1 * p (ends v)
private noncomputable def V (p : Label → ℝ≥0∞) (A C : SiteSet) :=
  ∑' x : A, ∑' y : C, p (x,y)
private noncomputable def bond (L : ℕ) (A B : SiteSet) (p : Label) :=
  if p.1 ∈ A ∧ p.2 ∈ B then ENNReal.ofReal (interaction L (p.2 - p.1)) else 0

private theorem bonds (A B : SiteSet) (f : Site → ℝ≥0∞) :
    (∑' p, bond L A B p * f p.2) = ∑' y : (B : Set Site), j L A y * f y := by
  rw [tsum_prod', tsum_comm, tsum_subtype (B : Set Site) (fun y => j L A y * f y)]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ B
  · rw [tsum_eq_sum (s := A) (fun x hx => by simp [bond,hx])]
    simp only [Set.indicator_apply, Finset.mem_coe, hy, ite_true, j, attachWeight,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by simp [bond,hx,hy]
  · simp [bond, hy]

private theorem weight (t : Test) (p : Label → ℝ≥0∞) (A : Fin 3 → SiteSet) (ω : Config) :
    labelledWeight L g a (test t p) (fun _ => ω) A = W L t (A 0) (A 2) (A 1) ω * V p (A 0) (A 2) := by
  have hv : (∑' v : Labels, (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) * p (ends v)) =
      V p (A 0) (A 2) := by
    erw [← ends.symm.tsum_eq, tsum_prod', V, tsum_subtype (↑(A 0) : Set Site)
      (fun x => ∑' y : A 2, p (x,y))]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A 0
    · erw [Set.indicator_of_mem hx, tsum_subtype (↑(A 2) : Set Site) (fun y => p (x,y))]
      exact tsum_congr fun y => by by_cases hy : y ∈ A 2 <;> simp [ends, a, Fin.prod_univ_succ, hx, hy]
    · simp [ends, a, Fin.prod_univ_succ, hx]
  let H (r s : Label) := bond L (A 0) (A 1) r * bond L (A 2) (A 1) s * t ω (A 1) r.2 s.2
  have hw : (∑' r, ∑' s, H r s) = W L t (A 0) (A 2) (A 1) ω := by
    simp only [H, mul_assoc, ENNReal.tsum_mul_left]
    rw [bonds (A 0) (A 1) (fun x => ∑' s : Label, bond L (A 2) (A 1) s * t ω (A 1) x s.2)]
    refine tsum_congr fun x => ?_
    rw [bonds (A 2) (A 1) (t ω (A 1) x), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => (mul_assoc ..).symm
  erw [← hw, ← hv, labelledWeight, ← (finTwoArrowEquiv Label).symm.tsum_eq, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun r => ?_
  rw [← ENNReal.tsum_mul_right, ← (Equiv.prodComm Site Site).tsum_eq]
  refine tsum_congr fun s => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  change (∏ i : Fin 2, bond L (A (g.ends i).1) (A (g.ends i).2)
    ((finTwoArrowEquiv Label).symm (r,(s.2,s.1)) i)) * _ * _ = _
  have he : bond L (A 1) (A 2) (s.2,s.1) = bond L (A 2) (A 1) s := by
    simp only [bond, and_comm, ← Bridge.interaction_neg L (s.1 - s.2), neg_sub]
  rw [Fin.prod_univ_two]
  change bond L (A 0) (A 1) r * bond L (A 1) (A 2) (s.2,s.1) * _ *
    (t ω (A 1) r.2 s.2 * p (ends v)) = _
  rw [he]; unfold H; ac_rfl

private abbrev triples : (SiteSet × SiteSet × SiteSet) ≃ (Fin 3 → SiteSet) :=
  ((Equiv.refl SiteSet).prodCongr (finTwoArrowEquiv SiteSet).symm).trans (Fin.consEquiv (fun _ : Fin 3 => SiteSet))

private theorem event (B : Fin 3 → SiteSet) (ω : Config) :
    ((∀ i, (B i : Set Site) ∈ clusters ω) ∧ Function.Injective B) ↔
      ω ∈ (cell (B 1 ∪ B 0) (B 2) ∩ cell ∅ (B 0)) ∩ cell (B 0) (B 1) := by
  have he (A : SiteSet) : ω ∈ cell ∅ A ↔ (A : Set Site) ∈ clusters ω := by
    have hc : closeAt ∅ ω = ω := Auxiliary271.closeAt_empty _
    simp [cell, clustersOff, clusters, hc, eq_comm]
  have hh (A C : SiteSet) (ha : ω ∈ cell ∅ A) :
      ω ∈ cell A C ↔ ω ∈ cell ∅ C ∧ C ≠ A := by simpa using cell_next ha C
  constructor
  · rintro ⟨hb, hi⟩
    have h i := (he _).mpr (hb i)
    have h1 := (hh _ _ (h 0)).mpr ⟨h 1,hi.ne (by decide : (1 : Fin 3) ≠ 0)⟩
    refine ⟨⟨?_,h 0⟩, h1⟩
    rw [Finset.union_comm, cell_next h1, hh _ _ (h 0)]
    exact ⟨⟨h 2,hi.ne (by decide : (2 : Fin 3) ≠ 0)⟩,hi.ne (by decide : (2 : Fin 3) ≠ 1)⟩
  · rintro ⟨⟨h2,h0⟩,h1⟩
    rw [Finset.union_comm, cell_next h1, hh _ _ h0] at h2
    rw [hh _ _ h0] at h1
    refine ⟨fun i => (he _).mp ?_, fun i j hij => ?_⟩
    · fin_cases i
      exacts [h0, h1.1, h2.1.1]
    · obtain ⟨⟨_,h20⟩,h21⟩ := h2
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h1.2 hij).elim | exact (h1.2 hij.symm).elim | exact (h20 hij).elim | exact (h20 hij.symm).elim | exact (h21 hij).elim | exact (h21 hij.symm).elim

private noncomputable def G (L : ℕ) (β : ℝ≥0) (t : Test) (A E C : SiteSet) :=
  rootProb L β A * shapeProb L β (E ∪ A) C * score L β t A A E C
private noncomputable def D (L : ℕ) (β : ℝ≥0) := flowG L β ^ 2 * chiReal L β ^ 3

private theorem genuine_sum {t : Test} (ht : Good t) (p : Label → ℝ≥0∞) :
    exposureG L β g (0 : Fin 3) a (test t p) =
    (∑' A, ∑' E, ∑' C, G L β t A E C * (V p A C / A.card)).toReal / D L β := by
  let P (B : Fin 3 → SiteSet) := (cell (B 1 ∪ B 0) (B 2) ∩ cell ∅ (B 0)) ∩ cell (B 0) (B 1)
  let F (B : Fin 3 → SiteSet) (ω : Config) :=
    (P B).indicator (W L t (B 0) (B 2) (B 1)) ω *
      (if 0 ∈ B 0 then V p (B 0) (B 2) / (B 0).card else 0)
  have hm (B) : Measurable (F B) := (((W_local ht _ _ _).1.indicator
    (((cm _ _).inter (cm _ _)).inter (cm _ _))).mul_const _)
  have hu : exposureUnit L β g a = D L β := by
    change cycleUnitT L β 2 * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2) = _
    rw [show (∑ i, a i : ℕ) = 2 by decide]
    norm_num [cycleUnitT,D]; ring
  unfold exposureG exposureSum
  rw [hu]
  congr 2
  trans ∫⁻ ω, ∑' B, F B ω ∂percolationMeasure L β
  · refine Eq.trans ?_ ((measurePreserving_eval (fun _ : Option (Fin 3) => percolationMeasure L β)
      none).lintegral_comp (Measurable.tsum hm))
    refine lintegral_congr fun ω => tsum_congr fun B => ?_
    dsimp only
    erw [weight]
    unfold Function.eval
    by_cases hb : ω none ∈ P B
    · unfold F
      erw [Set.indicator_of_mem hb]
      have hh := (event B _).mpr hb
      by_cases hz : (0 : Site) ∈ B (0 : Fin 3)
      · erw [ite_eq_left ⟨hh,hz⟩, ite_eq_left hz, mul_div_assoc]
      · erw [ite_eq_right (fun h => hz h.2), ite_eq_right hz, mul_zero]
    · unfold F
      erw [Set.indicator_of_notMem hb, zero_mul, ite_eq_right (fun h => hb ((event B _).mp h.1))]
  rw [lintegral_tsum fun B => (hm B).aemeasurable, ← triples.tsum_eq, tsum_prod']
  refine tsum_congr fun A => ?_
  rw [tsum_prod']
  refine tsum_congr fun E => tsum_congr fun C => ?_
  change (∫⁻ ω, ((cell (E ∪ A) C ∩ cell ∅ A) ∩ cell A E).indicator (W L t A C E) ω *
    (if 0 ∈ A then V p A C / A.card else 0) ∂percolationMeasure L β) = _
  have hm' := ((cm (E ∪ A) C).inter (cm ∅ A)).inter (cm A E)
  rw [lintegral_mul_const _ ((W_local ht _ _ _).1.indicator hm'), lintegral_indicator hm',
    joint_test _ _ _ (W_local ht _ _ _), G, rootProb, rootProb_eq]
  split <;> simp only [mul_zero, zero_mul, score]; ac_rfl

private abbrev Law := SiteSet → SiteSet → SiteSet → ℝ≥0∞
private noncomputable def J (L : ℕ) (β : ℝ≥0) (t : Test) (A E C : SiteSet) :=
  rootProb L β A * shapeProb L β E C * score L β t A A E C
private noncomputable def Iw (L : ℕ) (β : ℝ≥0) (t : Test) (A E C : SiteSet) :=
  rootProb L β A * shapeProb L β ∅ C * score L β t (A ∪ C) A E C
private noncomputable def marg (m : Law) (A E : SiteSet) (v : Site) :=
  ∑' C, if v ∈ C then m A E C else 0
private noncomputable def total (m : Law) (A E : SiteSet) := ∑' C, m A E C * C.card
private noncomputable def size (m : Law) := ∑' A, ∑' E, total m A E
private theorem tilt {t : Test} (hL : 1 ≤ L) (ht : Good t) (A E C : SiteSet) :
    Iw L β t A E C = J L β t A E C * closedFactor L β E ((A : Set Site) ∩ C) := by
  unfold Iw J score
  rw [mul_assoc, tilt_test hL A E C (W_local ht _ _ _)]
  ac_rfl
private theorem total_marg (m : Law) (A E : SiteSet) :
    (∑' v, marg m A E v) = total m A E := by
  unfold marg
  rw [tsum_comm]
  refine tsum_congr fun C => ?_
  rw [tsum_eq_sum (s := C) fun v hv => ite_eq_right hv]
  rw [Finset.sum_congr rfl fun v hv => ite_eq_left hv, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem site_mono (t : Test) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A E : SiteSet) (v : Site) :
    marg (G L β t) A E v ≤ marg (J L β t) A E v := by
  let f (K : Set Site) := finLift (score L β t A A E) K
  let R (U : SiteSet) := ∑' C, if v ∈ C then rootProb L β A * shapeProb L β U C * score L β t A A E C else 0
  have he (U : SiteSet) (hv : v ∉ U) : R U = rootProb L β A *
      ∫⁻ ω, f (clusterOff U ω v) ∂percolationMeasure L β := by
    simp_rw [clusterOff_of_notMem hv]
    rw [Auxiliary270.lintegral_f_cluster hβ U ⟨v,hv⟩ f]
    change R U = rootProb L β A * (∑' i : Auxiliary270.ExteriorSet U,
      Auxiliary270.prb L β U v i * (fun C => f (C : Set Site)) i.val)
    rw [sum_prb (L := L) (β := β) U ⟨v,hv⟩ (fun C => f (C : Set Site)), ← ENNReal.tsum_mul_left]
    unfold R
    exact tsum_congr fun C => by simp [f, finLift_coe, mul_ite, mul_assoc]
  change R (E ∪ A) ≤ R E
  by_cases hv : v ∈ E ∪ A
  · have hz (C : SiteSet) (hc : v ∈ C) : shapeProb L β (E ∪ A) C = 0 :=
      shapeProb_eq_zero fun hd => Finset.disjoint_left.mp hd hc hv
    apply le_trans (b := 0) _ bot_le
    rw [show R (E ∪ A) = 0 by
      unfold R
      trans ∑' _ : SiteSet, (0 : ℝ≥0∞)
      · exact tsum_congr fun C => by split <;> simp_all
      · simp]
  have hv' : v ∉ E := fun h => hv (Finset.mem_union_left _ h)
  rw [he _ hv, he E hv']
  apply mul_le_mul_right
  refine lintegral_mono_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have hh (U) := (hω v).subset (Auxiliary47.clusterOff_subset_cluster U ω v)
  rw [← (hh (E ∪ A)).coe_toFinset, ← (hh E).coe_toFinset, show f = _ from rfl]
  simp only [f, finLift_coe]
  apply score_mono
  intro y hy
  simp only [Set.Finite.mem_toFinset] at *
  refine ⟨hv',cluster_mono ?_ v hy.2⟩
  intro e
  by_cases h : ∃ a ∈ E, a ∈ e.1
  · have h' : ∃ a ∈ E ∪ A, a ∈ e.1 := h.imp fun a ha => ⟨Finset.mem_union_left _ ha.1,ha.2⟩
    simp only [closeAt, h, h', ite_true, le_refl]
  · simp only [closeAt,h,ite_false]; split <;> simp

private theorem total_bound {t : Test} (ht : Good t) (A E : SiteSet) :
    total (J L β t) A E ≤ pairWeight L β A E * mass L β E E := by
  unfold total mass
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  calc
    J L β t A E C * C.card ≤
        (rootProb L β A * shapeProb L β E C *
          (shapeProb L β A E * mergeRate L E A * mergeRate L E C)) * C.card :=
      by unfold J; gcongr; exact score_le ht A A E C
    _ = _ := by unfold pairWeight; ac_rfl

private theorem finite_J (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {t : Test} (ht : Good t) :
    size (J L β t) < ⊤ := by
  refine lt_of_le_of_lt (tsum_le_tsum fun A => tsum_le_tsum fun E => ?_) (pair_finite hL hβ)
  exact (total_bound ht A E).trans (mul_le_mul_right (mass_le hL hβ E E le_rfl) _)

private theorem tilt_mono {t : Test} (hL : 1 ≤ L) (ht : Good t) (A E : SiteSet) (v : Site) :
    marg (Iw L β t) A E v ≤ marg (J L β t) A E v := by
  refine tsum_le_tsum fun C => ?_
  by_cases hv : v ∈ C
  · simp only [hv, ite_true]
    rw [tilt hL ht]
    apply mul_le_of_le_one_right'
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr β.coe_nonneg) ENNReal.toReal_nonneg))
  · simp [hv]

private abbrev Vertex := SiteSet × SiteSet × Site

private noncomputable def row (m : Law) (u : Vertex) : ℝ≥0∞ := marg m u.1 u.2.1 u.2.2

private theorem row_sum (m : Law) : (∑' u, row m u) = size m := by
  rw [tsum_prod']
  exact tsum_congr fun A => by rw [tsum_prod']; exact tsum_congr (total_marg m A)

private theorem total_le_size (m : Law) (A E : SiteSet) : total m A E ≤ size m :=
  (le_tsum (total m A) E).trans (le_tsum (fun A => ∑' E, total m A E) A)

private theorem row_sub {m n : Law} (h : ∀ u, row n u ≤ row m u) (hf : size m < ⊤)
    (A E : SiteSet) :
    (∑' v, (marg m A E v - marg n A E v)) = total m A E - total n A E := by
  have ht : total m A E < ⊤ :=
    (total_le_size m A E).trans_lt hf
  apply ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ht.ne
    (by rw [← total_marg m, ← total_marg n]; exact tsum_le_tsum fun v => h (A,E,v)))
  rw [← total_marg n, ← total_marg m, ← tsum_add]
  exact tsum_congr fun v => tsub_add_cancel_of_le (h (A,E,v))

private theorem gap_row {t : Test} (ht : Good t) (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A E : SiteSet) :
    total (J L β t) A E - total (G L β t) A E ≤ pairWeight L β A E * gap L β A E := by
  let s : Test := fun ω K x y => 1 - t ω K x y
  have hs : Good s := fun K x y => by
    have h := ht K x y
    exact ⟨⟨measurable_const.sub h.1.1, fun ω η hη => congrArg (1 - ·) (h.1.2 ω η hη)⟩,
      fun _ => tsub_le_self⟩
  have hadd (U : SiteSet) :
      (∑' C, rootProb L β A * shapeProb L β U C * score L β t A A E C * C.card) +
      (∑' C, rootProb L β A * shapeProb L β U C * score L β s A A E C * C.card) =
      pairWeight L β A E * mass L β E U := by
    rw [← tsum_add, mass, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun C => ?_
    rw [← add_mul, ← mul_add, score_complement ht]
    unfold pairWeight
    ac_rfl
  have hj : total (J L β t) A E + total (J L β s) A E =
      pairWeight L β A E * mass L β E E := hadd E
  have hg : total (G L β t) A E + total (G L β s) A E =
      pairWeight L β A E * mass L β E (E ∪ A) := hadd (E ∪ A)
  have hmono : total (G L β s) A E ≤ total (J L β s) A E := by
    rw [← total_marg, ← total_marg]
    exact tsum_le_tsum fun v => site_mono s hβ A E v
  have hfin : total (J L β s) A E ≠ ⊤ :=
    ((total_le_size (J L β s) A E).trans_lt (finite_J hL hβ hs)).ne
  calc
    _ ≤ (total (J L β t) A E + total (J L β s) A E) -
        (total (G L β t) A E + total (G L β s) A E) := by
      have he : total (J L β t) A E - total (G L β t) A E =
          (total (J L β t) A E + total (J L β s) A E) -
          (total (G L β t) A E + total (J L β s) A E) := by
        apply ENNReal.eq_sub_of_add_eq
        · refine ENNReal.add_ne_top.mpr ⟨?_,hfin⟩
          rw [← total_marg (G L β t)]
          exact ne_top_of_le_ne_top ((total_le_size (J L β t) A E).trans_lt
            (finite_J hL hβ ht)).ne (by
              rw [← total_marg (J L β t)]
              exact tsum_le_tsum fun v => site_mono t hβ A E v)
        · rw [← add_assoc, tsub_add_cancel_of_le (by
            rw [← total_marg (G L β t), ← total_marg (J L β t)]
            exact tsum_le_tsum fun v => site_mono t hβ A E v)]
      exact he.le.trans (tsub_le_tsub_left (add_le_add_right hmono _) _)
    _ = _ := by
      rw [hj, hg, gap, ENNReal.mul_sub]
      intro _ _
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL _ _))

private theorem overlap_row {t : Test} (ht : Good t) (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A E : SiteSet) :
    total (J L β t) A E - total (Iw L β t) A E ≤ pairWeight L β A E * overlap L β A E := by
  have hfi : total (Iw L β t) A E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((total_le_size (J L β t) A E).trans_lt (finite_J hL hβ ht)).ne ?_
    rw [← total_marg (Iw L β t), ← total_marg (J L β t)]
    exact tsum_le_tsum fun v => tilt_mono hL ht A E v
  have he (C : SiteSet) :
      J L β t A E C * C.card - Iw L β t A E C * C.card =
      J L β t A E C * C.card * (1 - closedFactor L β E ((A : Set Site) ∩ C)) := by
    rw [tilt hL ht, ENNReal.mul_sub, mul_one]
    · congr 1
      ac_rfl
    · exact fun _ _ => ne_top_of_le_ne_top ((total_le_size (J L β t) A E).trans_lt
        (finite_J hL hβ ht)).ne (le_tsum (fun C => J L β t A E C * C.card) C)
  rw [show total (J L β t) A E - total (Iw L β t) A E =
      ∑' C, (J L β t A E C * C.card - Iw L β t A E C * C.card) by
    apply (ENNReal.eq_sub_of_add_eq hfi ?_).symm
    rw [total, total, ← tsum_add]
    exact tsum_congr fun C => tsub_add_cancel_of_le (by
      rw [tilt hL ht]
      exact mul_le_mul_left (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr β.coe_nonneg) ENNReal.toReal_nonneg)))) _)]
  rw [overlap, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  rw [he]
  calc
    _ ≤ (rootProb L β A * shapeProb L β E C *
        (shapeProb L β A E * mergeRate L E A * mergeRate L E C)) * C.card *
        (1 - closedFactor L β E ((A : Set Site) ∩ C)) := by
      unfold J
      gcongr
      exact score_le ht A A E C
    _ = _ := by unfold pairWeight edge; ac_rfl

private noncomputable def weighted {ι : Type*} (μ : ι → ℝ≥0∞) (p : ι → ℂ) : ℂ :=
  ∑' i, (μ i).toReal * p i

private theorem weighted_summable {ι : Type*} {μ : ι → ℝ≥0∞} {p : ι → ℂ}
    (hμ : (∑' i, μ i) < ⊤) (hp : ∀ i, ‖p i‖ ≤ 1) :
    Summable (fun i => (μ i).toReal * p i) := by
  apply Summable.of_eNorm
  refine ne_top_of_le_ne_top hμ.ne (tsum_le_tsum fun i => ?_)
  rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hμ.ne (le_tsum μ i))]
  apply mul_le_of_le_one_right'
  simpa only [← ofReal_norm, ENNReal.ofReal_le_one] using hp i

private theorem weighted_bound {ι : Type*} {μ : ι → ℝ≥0∞} {p : ι → ℂ}
    (hμ : (∑' i, μ i) < ⊤) (hp : ∀ i, ‖p i‖ ≤ 1) :
    ‖weighted μ p‖ ≤ (∑' i, μ i).toReal := by
  have hb : ‖weighted μ p‖ₑ ≤ ∑' i, μ i := by
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i => ?_)
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hμ.ne (le_tsum μ i))]
    apply mul_le_of_le_one_right'
    simpa only [← ofReal_norm, ENNReal.ofReal_le_one] using hp i
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hμ.ne hb

private theorem weighted_sub {ι : Type*} {μ ν : ι → ℝ≥0∞} {p : ι → ℂ} (h : ν ≤ μ)
    (hμ : (∑' i, μ i) < ⊤) (hp : ∀ i, ‖p i‖ ≤ 1) :
    weighted μ p - weighted ν p = weighted (fun i => μ i - ν i) p := by
  have hν := (tsum_le_tsum h).trans_lt hμ
  unfold weighted
  rw [← Summable.tsum_sub (weighted_summable hμ hp) (weighted_summable hν hp)]
  refine tsum_congr fun i => ?_
  rw [← sub_mul, ENNReal.toReal_sub_of_le (h i)
    (ne_top_of_le_ne_top hμ.ne (le_tsum μ i)), Complex.ofReal_sub]

private theorem norm_row_sub {m n : Law} (h : ∀ u, row n u ≤ row m u)
    (hm : size m < ⊤) {b : Vertex → ℂ} (hb : ∀ u, ‖b u‖ ≤ 1)
    (F : SiteSet → SiteSet → ℝ≥0∞)
    (hF : ∀ A E, total m A E - total n A E ≤ F A E) (hfin : (∑' A, ∑' E, F A E) < ⊤) :
    ‖weighted (row m) b - weighted (row n) b‖ ≤ (∑' A, ∑' E, F A E).toReal := by
  have hsum : (∑' u : Vertex, (row m u - row n u)) ≤ ∑' A, ∑' E, F A E := by
    rw [tsum_prod']
    refine tsum_le_tsum fun A => ?_
    rw [tsum_prod']
    exact tsum_le_tsum fun E => (row_sub h hm A E).le.trans (hF A E)
  rw [weighted_sub h ((row_sum m).symm ▸ hm) hb]
  exact (weighted_bound (hsum.trans_lt hfin) hb).trans (ENNReal.toReal_mono hfin.ne hsum)

private noncomputable def phase (θ : UnitAddTorus (Fin 6)) (u : Vertex) : ℂ :=
  conj (fourierMark θ u.1) * mFourier u.2.2 θ

private theorem phase_le (θ : UnitAddTorus (Fin 6)) (u : Vertex) : ‖phase θ u‖ ≤ 1 := by
  rw [phase, norm_mul, Complex.norm_conj, Auxiliary257.norm_mFourier_eq_one, mul_one]
  exact Auxiliary265.norm_fourierMark_le θ _

private theorem norm_main (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hq : ∀ E x y, 0 ≤ offDeficit L β E 1 1 x y)
    {t : Test} (ht : Good t) (θ : UnitAddTorus (Fin 6)) :
    ‖weighted (row (Iw L β t)) (phase θ) / (D L β : ℂ) -
      weighted (row (G L β t)) (phase θ) / (D L β : ℂ)‖ ≤
      lossQ L β / D L β + (boundaryMass L β).toReal := by
  have hf := finite_J hL hβ ht
  have hm (U : SiteSet → SiteSet → SiteSet) (hU : ∀ A E, E ⊆ U A E) :
      (∑' A, ∑' E, pairWeight L β A E * mass L β E (U A E)) < ⊤ := by
    refine (tsum_le_tsum fun A => tsum_le_tsum fun E => ?_).trans_lt (pair_finite hL hβ)
    exact mul_le_mul_right (mass_le hL hβ E (U A E) (hU A E)) _
  have hd : (∑' A, ∑' E, pairWeight L β A E * gap L β A E) < ⊤ :=
    (tsum_le_tsum fun A => tsum_le_tsum fun E => mul_le_mul_right tsub_le_self _).trans_lt
      (hm (fun _ E => E) (fun _ _ => le_rfl))
  have ho : (∑' A, ∑' E, pairWeight L β A E * overlap L β A E) < ⊤ := by
    refine (tsum_le_tsum fun A => tsum_le_tsum fun E => mul_le_mul_right ?_ _).trans_lt
      (hm (fun _ E => E) (fun _ _ => le_rfl))
    exact tsum_le_tsum fun C => (mul_le_of_le_one_right' tsub_le_self).trans_eq (by
      unfold edge
      ac_rfl)
  have hg := norm_row_sub (fun u => site_mono t hβ u.1 u.2.1 u.2.2) hf (phase_le θ) _
    (gap_row ht hL hβ) hd
  have hi := norm_row_sub (fun u => tilt_mono hL ht u.1 u.2.1 u.2.2) hf (phase_le θ) _
    (overlap_row ht hL hβ) ho
  have hD : 0 < D L β := mul_pos (sq_pos_of_pos (Auxiliary243.flowG_pos hL hβ)) (pow_pos (chi_pos hβ) 3)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [← overlap_formula hL hβ, ← gap_formula hL hβ hq]
  change _ ≤ _ / D L β + _ / D L β
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right hD).mpr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (weighted (row (J L β t)) (phase θ)) _).trans ?_
  rw [norm_sub_rev (weighted (row (Iw L β t)) (phase θ))]
  exact (add_le_add hi hg).trans_eq (add_comm ..)

private abbrev Shapes := SiteSet × SiteSet × SiteSet
private abbrev EndLabels (u : Shapes) := (u.1 : Set Site) × (u.2.2 : Set Site)

private noncomputable def resolved (m : Law) (u : Σ q, EndLabels q) : ℝ≥0∞ :=
  m u.1.1 u.1.2.1 u.1.2.2 / u.1.1.card
private noncomputable def character (θ : UnitAddTorus (Fin 6)) (u : Σ q, EndLabels q) : ℂ :=
  mFourier (u.2.2.val - u.2.1.val) θ
private noncomputable def rightLabels (m : Law) (u : Vertex × SiteSet) : ℝ≥0∞ :=
  if u.1.2.2 ∈ u.2 then m u.1.1 u.1.2.1 u.2 else 0

private theorem resolved_total (m : Law) (h0 : ∀ E C, m ∅ E C = 0) :
    (∑' j, resolved m j) = size m := by
  rw [tsum_sigma', tsum_prod']
  refine tsum_congr fun A => ?_
  rw [tsum_prod']
  refine tsum_congr fun E => tsum_congr fun C => ?_
  change (∑' _ : EndLabels (A,E,C), m A E C / A.card) = _
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  change (Fintype.card (EndLabels (A,E,C)) : ℝ≥0∞) * _ = _
  rw [show Fintype.card (EndLabels (A,E,C)) = A.card * C.card by
    change Fintype.card (↥A × ↥C) = _
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe], Nat.cast_mul]
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [h0]
  rw [mul_comm (A.card : ℝ≥0∞) C.card, mul_assoc,
    ENNReal.mul_div_cancel (by exact_mod_cast hA.card_pos.ne') (ENNReal.natCast_ne_top _), mul_comm]

private theorem mark_card (θ : UnitAddTorus (Fin 6)) (B : SiteSet) :
    (∑' x : (B : Set Site), mFourier x.val θ) = (B.card : ℂ) * fourierMark θ B := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  rw [fourierMark]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Complex.ofReal_natCast, ← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast hB.card_pos.ne'), one_mul]

private theorem label_average (θ : UnitAddTorus (Fin 6)) (A C : SiteSet) :
    (∑' x : (A : Set Site), ∑' y : (C : Set Site), mFourier (y.val - x.val) θ) =
      (A.card : ℂ) * (conj (fourierMark θ A) * ((C.card : ℂ) * fourierMark θ C)) := by
  calc
    _ = ∑' x : (A : Set Site), ((C.card : ℂ) * fourierMark θ C) * conj (mFourier x.val θ) := by
      refine tsum_congr fun x => ?_
      simp only [sub_eq_add_neg, mFourier_add, mFourier_neg, tsum_mul_right, mark_card]
    _ = _ := by
      rw [tsum_mul_left, ← Complex.conj_tsum, mark_card, map_mul, Complex.conj_natCast]
      ring

private theorem resolved_weighted (m : Law) (h0 : ∀ E C, m ∅ E C = 0) (hm : size m < ⊤)
    (θ : UnitAddTorus (Fin 6)) :
    weighted (resolved m) (character θ) =
      ∑' u : Shapes, (m u.1 u.2.1 u.2.2).toReal *
        (conj (fourierMark θ u.1) * ((u.2.2.card : ℂ) * fourierMark θ u.2.2)) := by
  have hf : (∑' j, resolved m j) < ⊤ := by rw [resolved_total m h0]; exact hm
  have hp (i : Σ q, EndLabels q) : ‖character θ i‖ ≤ 1 :=
    (Auxiliary257.norm_mFourier_eq_one θ (i.2.2.val - i.2.1.val)).le
  have hs := weighted_summable hf hp
  unfold weighted
  rw [hs.tsum_sigma' hs.sigma_factor]
  refine tsum_congr fun ⟨A,E,C⟩ => ?_
  change (∑' z : EndLabels (A,E,C), ((m A E C / A.card).toReal : ℂ) *
    mFourier (z.2.val - z.1.val) θ) = _
  let b (z : EndLabels (A,E,C)) := mFourier (z.2.val - z.1.val) θ
  have hs' : Summable b := (hasSum_fintype b).summable
  change (∑' z, ((m A E C / A.card).toReal : ℂ) * b z) = _
  rw [hs'.tsum_mul_left, hs'.tsum_prod]
  change ((m A E C / A.card).toReal : ℂ) * (∑' x : (A : Set Site),
    ∑' y : (C : Set Site), mFourier (y.val - x.val) θ) = _
  rw [label_average]
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [h0]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hA.card_pos.ne')]

private theorem right_total (m : Law) : (∑' u, rightLabels m u) = size m := by
  rw [tsum_prod']
  exact row_sum m

private theorem row_weighted (m : Law) (hm : size m < ⊤) (θ : UnitAddTorus (Fin 6)) :
    weighted (row m) (phase θ) =
      ∑' u : Shapes, (m u.1 u.2.1 u.2.2).toReal *
        (conj (fourierMark θ u.1) * ((u.2.2.card : ℂ) * fourierMark θ u.2.2)) := by
  let e : (Shapes × Site) ≃ (Vertex × SiteSet) :=
    ⟨fun u => ((u.1.1,u.1.2.1,u.2),u.1.2.2), fun u => ((u.1.1,u.1.2.1,u.2),u.1.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let μ := rightLabels m
  let p : Vertex × SiteSet → ℂ := phase θ ∘ Prod.fst
  have hf : (∑' u, μ u) < ⊤ := (right_total m).symm ▸ hm
  have hp (u) : ‖p u‖ ≤ 1 := phase_le θ u.1
  have hs := weighted_summable hf hp
  have he : weighted μ p = weighted (row m) (phase θ) := by
    unfold weighted
    rw [hs.tsum_prod]
    refine tsum_congr fun u => ?_
    change (∑' C, ((μ (u,C)).toReal : ℂ) * phase θ u) = _
    rw [tsum_mul_right (f := fun C => ((μ (u,C)).toReal : ℂ)), ← Complex.ofReal_tsum]
    rw [← ENNReal.tsum_toReal_eq (fun C => ne_top_of_le_ne_top hf.ne (le_tsum μ (u,C)))]
    rfl
  rw [← he, weighted, ← e.tsum_eq]
  have hs' : Summable (fun c => ((μ (e c)).toReal : ℂ) * p (e c)) := (e.summable_iff).2 hs
  rw [hs'.tsum_prod]
  refine tsum_congr fun ⟨A,E,C⟩ => ?_
  change (∑' v : Site, ((if v ∈ C then m A E C else 0).toReal : ℂ) *
    (conj (fourierMark θ A) * mFourier v θ)) = _
  rw [tsum_eq_sum (s := C) fun v hv => by simp [hv]]
  rw [Finset.sum_congr rfl (fun v hv => by rw [ite_eq_left hv]), ← Finset.mul_sum]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  exact (Finset.sum_coe_sort C (fun v => mFourier v θ)).symm.trans
    ((tsum_fintype (fun v : C => mFourier v.val θ)).symm.trans (mark_card θ C))

private theorem ofReal_parts (q : ℝ) :
    (ENNReal.ofReal q).toReal - (ENNReal.ofReal (-q)).toReal = q := by
  rcases le_total 0 q with h | h
  · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
  · simp [ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_eq_zero.mpr h]

private theorem weighted_parts {ι : Type*} (μ : ι → ℝ≥0∞) (p : ι → ℂ)
    (hμ : (∑' i, μ i) < ⊤) (hp : ∀ i, ‖p i‖ ≤ 1)
    (part : ℂ →L[ℝ] ℝ) (hpart : ∀ z, |part z| ≤ ‖z‖) :
    (∑' i, μ i * ENNReal.ofReal (part (p i))).toReal -
      (∑' i, μ i * ENNReal.ofReal (-part (p i))).toReal = part (weighted μ p) := by
  have hf (q : ι → ℝ) (hq : ∀ i, q i ≤ 1) :
      (∑' i, μ i * ENNReal.ofReal (q i)) < ⊤ := by
    exact (tsum_le_tsum fun i =>
      mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hq i))).trans_lt hμ
  have hpos := hf (fun i => part (p i)) (fun i => (le_abs_self _).trans ((hpart _).trans (hp i)))
  have hneg := hf (fun i => -part (p i)) (fun i => (neg_le_abs _).trans ((hpart _).trans (hp i)))
  rw [ENNReal.tsum_toReal_eq fun i => ne_top_of_le_ne_top hpos.ne (le_tsum _ i),
    ENNReal.tsum_toReal_eq fun i => ne_top_of_le_ne_top hneg.ne (le_tsum _ i),
    ← Summable.tsum_sub (ENNReal.summable_toReal hpos.ne) (ENNReal.summable_toReal hneg.ne),
    weighted, part.map_tsum (weighted_summable hμ hp)]
  refine tsum_congr fun i => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, ofReal_parts]
  exact (part.map_smul ((μ i).toReal) (p i)).symm

private noncomputable def component (L : ℕ) (β : ℝ≥0) (t : Test) (θ : UnitAddTorus (Fin 6))
    (part : ℂ → ℝ) : ℝ :=
  exposureG L β g (0 : Fin 3) a (test t (fun q => ENNReal.ofReal (part (mFourier (q.2 - q.1) θ))))

private theorem component_sum {t : Test} (ht : Good t) (θ : UnitAddTorus (Fin 6)) (part : ℂ → ℝ) :
    component L β t θ part =
      (∑' i, resolved (G L β t) i * ENNReal.ofReal (part (character θ i))).toReal / D L β := by
  rw [component, genuine_sum ht]
  congr 2
  rw [tsum_sigma', tsum_prod']
  refine tsum_congr fun A => ?_
  rw [tsum_prod']
  refine tsum_congr fun E => tsum_congr fun C => ?_
  rw [tsum_prod', V, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by
    simp only [resolved, character, div_eq_mul_inv]
    ac_rfl

private noncomputable def genuine (L : ℕ) (β : ℝ≥0) (t : Test) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  ((component L β t θ Complex.re - component L β t θ (fun z => -z.re) : ℝ) : ℂ) +
    Complex.I * ((component L β t θ Complex.im - component L β t θ (fun z => -z.im) : ℝ) : ℂ)

private theorem genuine_weighted {t : Test} (ht : Good t) (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    genuine L β t θ = weighted (row (G L β t)) (phase θ) / (D L β : ℂ) := by
  have hm : size (G L β t) < ⊤ := by
    rw [← row_sum]
    exact (tsum_le_tsum fun u : Vertex => site_mono t hβ u.1 u.2.1 u.2.2).trans_lt
      ((row_sum _).symm ▸ finite_J hL hβ ht)
  have h0 (E C : SiteSet) : G L β t ∅ E C = 0 := by
    rw [G, rootProb, rootProb_eq]
    simp
  let μ := resolved (G L β t)
  let p := character θ
  have hr := weighted_parts μ p ((resolved_total _ h0).symm ▸ hm)
    (fun i => (Auxiliary257.norm_mFourier_eq_one θ _).le) Complex.reCLM Complex.abs_re_le_norm
  have hi := weighted_parts μ p ((resolved_total _ h0).symm ▸ hm)
    (fun i => (Auxiliary257.norm_mFourier_eq_one θ _).le) Complex.imCLM Complex.abs_im_le_norm
  simp only [Complex.reCLM_apply] at hr
  simp only [Complex.imCLM_apply] at hi
  rw [genuine, component_sum ht, component_sum ht, component_sum ht, component_sum ht, ← sub_div,
    ← sub_div, hr, hi, Complex.ofReal_div, Complex.ofReal_div, ← mul_div_assoc, ← add_div]
  rw [mul_comm Complex.I, Complex.re_add_im, resolved_weighted _ h0 hm, row_weighted _ hm]

private theorem inner_weighted {t : Test} (ht : Good t) (hb : ∀ ω E x y, t ω E x y ≤ 1)
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let B := markedBlock L β (fun ω E x y => ((t ω E x y).toReal : ℂ))
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      conj (X (cluster ω 0)) * B X (cluster ω 0)) (percolationMeasure L β) ∧
    clusterInner L β X (B X) = weighted (row (Iw L β t)) (phase θ) / (D L β : ℂ) := by
  intro X B
  have hbound (ω E x y) : ‖((t ω E x y).toReal : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_toReal_le).trans (hb ω E x y)
  obtain ⟨hi, hf⟩ := inner_formula hL hβ _ hbound θ
  refine ⟨hi, hf.trans ?_⟩
  congr 1
  have hm : size (Iw L β t) < ⊤ := by
    rw [← row_sum]
    exact (tsum_le_tsum fun u : Vertex => tilt_mono hL ht u.1 u.2.1 u.2.2).trans_lt
      ((row_sum _).symm ▸ finite_J hL hβ ht)
  rw [row_weighted _ hm]
  let e : Shapes ≃ Shapes := (Equiv.refl SiteSet).prodCongr (Equiv.prodComm SiteSet SiteSet)
  let μ (u : Shapes) := Iw L β t u.1 u.2.2 u.2.1 * u.2.1.card
  let p (u : Shapes) := conj (X u.1) * X u.2.1
  have hμ : (∑' u, μ u) < ⊤ := by
    rw [← e.tsum_eq, tsum_prod']
    have he (A : SiteSet) : (∑' p : SiteSet × SiteSet, μ (e (A,p))) = ∑' E, total (Iw L β t) A E := by
      rw [tsum_prod']
      rfl
    exact (tsum_congr he).symm ▸ hm
  have hs := weighted_summable hμ (p := p) (fun u => by
    change ‖conj (X u.1) * X u.2.1‖ ≤ 1
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right (Auxiliary265.norm_fourierMark_le θ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using Auxiliary265.norm_fourierMark_le θ (u.2.1 : Set Site)))
  have he : (∑' u : Shapes, (Iw L β t u.1 u.2.1 u.2.2).toReal *
      (conj (X u.1) * ((u.2.2.card : ℂ) * X u.2.2))) = weighted μ p := by
    rw [weighted, ← e.tsum_eq]
    refine tsum_congr fun u => ?_
    change ((Iw L β t u.1 u.2.2 u.2.1).toReal : ℂ) *
      (conj (X u.1) * (u.2.1.card * X u.2.1)) =
      ((Iw L β t u.1 u.2.2 u.2.1 * u.2.1.card).toReal : ℂ) * (conj (X u.1) * X u.2.1)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  change _ = (∑' u : Shapes, (Iw L β t u.1 u.2.1 u.2.2).toReal *
      (conj (X u.1) * ((u.2.2.card : ℂ) * X u.2.2)))
  rw [he, weighted, hs.tsum_prod]
  refine tsum_congr fun A => ?_
  rw [(hs.prod_factor A).tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun C => ?_
  rw [kernel_score hL hβ ht A C, ENNReal.tsum_toReal_eq (fun E => ?_), Complex.ofReal_tsum]
  · simp only [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun E => ?_
    simp only [μ, p, Iw, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _)
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL _ _)))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL _ _)))
      (score_le ht _ _ _ _)

/-- The two errors are the endpoint deletion loss and the common-boundary loss. The pointwise
comparison holds at every subcritical intensity. -/
private theorem pointwise_comparison (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hq : ∀ E x y, 0 ≤ offDeficit L β E 1 1 x y) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → Set Bond → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0)
    (hf : Measurable (fun s : Set (Fin 6 → ℤ) × Set Bond × (Fin 6 → ℤ) × (Fin 6 → ℤ) => f s.1 s.2.1 s.2.2.1 s.2.2.2))
    (h1 : ∀ E b x y, f E b x y ≤ 1) :
    let t := fun (ω : Bond → Bool) (E : Set (Fin 6 → ℤ)) x y =>
      f E {e : Bond | ω e = true ∧ ∀ v ∈ e.1, v ∈ E} x y
    let X := fourierMark θ
    let B := markedBlock L β (fun ω E x y => (t ω E x y : ℂ))
    let comp := fun (part : ℂ → ℝ) =>
      exposureG L β (ContactGraph.path 2 false) (0 : Fin 3) (![1, 0, 1] : Fin 3 → ℕ) (fun η A ℓ v =>
        (t (η (1 : Fin 3)) (A (1 : Fin 3)) (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1 : ℝ≥0∞) *
          ENNReal.ofReal (part (mFourier
            (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ)))
    let result := ((comp Complex.re - comp (fun z => -z.re) : ℝ) : ℂ) +
      Complex.I * ((comp Complex.im - comp (fun z => -z.im) : ℝ) : ℂ)
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      conj (X (cluster ω 0)) * B X (cluster ω 0)) (percolationMeasure L β) ∧
    ‖clusterInner L β X (B X) - result‖ ≤
      lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) + (boundaryMass L β).toReal := by
  intro t X B comp result
  let s : Test := fun ω E x y => (t ω E x y : ℝ≥0∞)
  have hs (ω E x y) : s ω E x y ≤ 1 := by
    change (↑(f E {e : Bond | ω e = true ∧ ∀ v ∈ e.1, v ∈ E} x y) : ℝ≥0∞) ≤ ↑(1 : ℝ≥0)
    exact ENNReal.coe_le_coe.mpr (h1 ..)
  have hgood : Good s := by
    intro E x y
    let b (ω : Config) : Set Bond := {e | ω e = true ∧ ∀ v ∈ e.1, v ∈ (E : Set Site)}
    have hm : Measurable b := by
      apply measurable_setOfPred.comp
      refine measurable_pi_iff.mpr fun e => ?_
      have hme : MeasurableSet {ω : Config | ω e = true} :=
        measurableSet_eq_fun (measurable_pi_apply e) measurable_const
      have hc : Measurable (fun _ : Config => ∀ v ∈ e.1, v ∈ E) := measurable_const
      exact measurableSet_setOfPred.mp (hme.inter (measurableSet_setOfPred.mpr hc))
    have hmap : Measurable (fun ω => ((E : Set Site), b ω, x, y)) :=
      measurable_const.prodMk (hm.prodMk measurable_const)
    have ht' : Measurable (fun ω => (f E (b ω) x y : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (hf.comp hmap)
    refine ⟨⟨ht', ?_⟩, fun ω => hs ω E x y⟩
    intro ω η he
    have h : b ω = b η := by
      ext e
      change (ω e = true ∧ ∀ v ∈ e.1, v ∈ E) ↔ (η e = true ∧ ∀ v ∈ e.1, v ∈ E)
      by_cases h : ∀ v ∈ e.1, v ∈ E
      · rw [he e h]
      · simp [h]
    exact congrArg (fun b : Set Bond => (f E b x y : ℝ≥0∞)) h
  obtain ⟨hI, hEq⟩ := inner_weighted hgood hs hL hβ θ
  change Integrable _ _ ∧ ‖clusterInner L β X (B X) - genuine L β s θ‖ ≤ _
  refine ⟨hI, ?_⟩
  rw [show clusterInner L β X (B X) = _ from hEq, genuine_weighted hgood hL hβ θ]
  exact norm_main hL hβ hq hgood θ

end Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB.PathComparison
end Z6
end
