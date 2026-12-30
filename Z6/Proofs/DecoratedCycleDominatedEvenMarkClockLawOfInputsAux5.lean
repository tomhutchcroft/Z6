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

/-! # Two contacts with a test on the central cluster -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB.PathComparison
open Auxiliary93

private theorem kernel_domination (L : ℕ) (β : ℝ≥0) (g : ContactMultiplier)
    (hg : ∀ ω E x y, ‖g ω E x y‖ₑ ≤ 1) (A B : Finset Site) :
    ‖markedContactKernel L β g A B‖ₑ ≤ Auxiliary93.kernel L β A B := by
  classical
  let U := A ∪ B
  let a := fun x => ENNReal.ofReal (attachWeight L A x)
  let b := fun x => ENNReal.ofReal (attachWeight L B x)
  let S := fun (ω : Bond → Bool) => ∑' u, a u * ∑' v : clusterOff U ω u, b v
  have hb (u v : Site) : MeasurableSet {ω | v ∈ clusterOff U ω u} :=
    Auxiliary257.measurableSet_mem_clusterOff U u v
  have hs (ω : Bond → Bool) (u : Site) : (∑' v : clusterOff U ω u, b v) =
      ∑' v, {q : Bond → Bool | v ∈ clusterOff U q u}.indicator (fun _ => b v) ω := by
    rw [tsum_subtype (clusterOff U ω u) b]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  unfold markedContactKernel
  refine (eNorm_integral_le_lintegral_eNorm _).trans <| (lintegral_mono (g := S) ?_).trans_eq ?_
  · intro ω
    change _ ≤ ∑' u, a u * ∑' v : clusterOff U ω u, b v
    rw [← Auxiliary257.tsum_clustersOff_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun E => ?_)
    rw [← ENNReal.tsum_mul_right]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun x => ?_)
    rw [← ENNReal.tsum_mul_left]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun y => ?_)
    simp only [eNorm_mul]
    refine (mul_le_of_le_one_right' (hg _ _ _ _)).trans_eq ?_
    simp only [a, b, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Auxiliary257.attachWeight_nonneg ..)]
  · simp only [S, hs]
    have hmeas (u v : Site) : Measurable ({ω | v ∈ clusterOff U ω u}.indicator (fun _ => b v)) :=
      measurable_const.indicator (hb u v)
    rw [lintegral_tsum fun u => ((Measurable.tsum (hmeas u)).const_mul _).aemeasurable]
    apply tsum_congr
    intro u
    rw [lintegral_const_mul _ (Measurable.tsum (hmeas u)),
      lintegral_tsum fun v => (hmeas u v).aemeasurable, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun v => by
      rw [lintegral_indicator_const (hb u v)]
      change a u * (b v * twoPointOff L β U u v) = a u * twoPointOff L β U u v * b v
      ac_rfl

private theorem kernel_ne_top (L : ℕ) (β : ℝ≥0) (A B : Finset Site) :
    Auxiliary93.kernel L β A B ≠ ⊤ := by
  let a := fun x => ENNReal.ofReal (attachWeight L A x)
  let b := fun x => ENNReal.ofReal (attachWeight L B x)
  have h (D : Finset Site) : ∑' x, ENNReal.ofReal (attachWeight L D x) ≠ ⊤ :=
    Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L D) (Auxiliary257.summable_attachWeight L D)
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (h A) (h B))
  change (∑' u, ∑' v, a u * twoPointOff L β (A ∪ B) u v * b v) ≤ (∑' u, a u) * ∑' v, b v
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun v => mul_le_mul_left (mul_le_of_le_one_right' (prob_le_one : twoPointOff L β (A ∪ B) u v ≤ 1)) _

variable {L : ℕ} {β : ℝ≥0}

private theorem shift_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactMultiplier) (hg : ∀ η E x y, ‖g η E x y‖ₑ ≤ 1)
    (θ : UnitAddTorus (Fin 6)) (A B : Finset Site) :
    (∑' z : Site, ‖markedContactKernel L β g A (B.image (· + z)) *
      fourierMark θ (B.image (· + z) : Set Site)‖ₑ) ≤
      ENNReal.ofReal (chiReal L β * A.card * B.card) := by
  refine le_trans (tsum_le_tsum fun z => ?_) (kernel_shift_majorant hL hβ A B)
  rw [eNorm_mul, enorm_real _ (kernel_ne_top L β A _)]
  apply le_trans _ (kernel_domination L β g hg A _)
  apply mul_le_of_le_one_right'
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ _)

private theorem block_formula (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactMultiplier) (hg : ∀ η E x y, ‖g η E x y‖ₑ ≤ 1)
    (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ‖markedBlock L β g (fourierMark θ) A‖ₑ ≤ ENNReal.ofReal ((flowG L β ^ 2)⁻¹) ∧
    markedBlock L β g (fourierMark θ) A =
      (∑' B : Finset Site, ((shapeProb L β ∅ B * B.card).toReal : ℂ) *
        (markedContactKernel L β g A B * fourierMark θ B)) /
        ((flowG L β ^ 2 * chiReal L β ^ 2 * A.card : ℝ) : ℂ) := by
  let H (B : Finset Site) := markedContactKernel L β g A B * fourierMark θ B
  let R (B : Finset Site) := (∑' z, H (B.image (· + z))) /
    ((flowG L β ^ 2 * chiReal L β * A.card * B.card : ℝ) : ℂ)
  have hR (B : Finset Site) : ‖R B‖ₑ ≤ ENNReal.ofReal ((flowG L β ^ 2)⁻¹) := by
    obtain rfl | ha := A.eq_empty_or_nonempty
    · simp [R]
    obtain rfl | hb := B.eq_empty_or_nonempty
    · simp [R]
    have hG := Auxiliary243.flowG_pos hL hβ
    have ha' : (0 : ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
    have hb' : (0 : ℝ) < B.card := Nat.cast_pos.mpr hb.card_pos
    have hχ := chi_pos hβ
    have hd : 0 < flowG L β ^ 2 * chiReal L β * (A.card : ℝ) * B.card := by positivity
    unfold R
    rw [enorm_div_real _ hd]
    apply (ENNReal.div_le_div_right (eNorm_tsum_le_tsum_eNorm.trans
      (shift_bound hL hβ g hg θ A B)) _).trans_eq
    rw [← ENNReal.ofReal_div_of_pos hd]
    congr 1
    field_simp
  have hm := susceptibility_lt_top hβ
  have hbound : (∑' B : Finset Site, rootedMass L β B * ‖R B‖ₑ) ≤
      susceptibility L β * ENNReal.ofReal ((flowG L β ^ 2)⁻¹) := by
    rw [← root_mass_total hβ, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun B => mul_le_mul_right (hR B) _
  have he := (weighted_data hβ (finLift R)
    (by simpa only [finLift_coe] using hbound.trans_lt (ENNReal.mul_lt_top hm ENNReal.ofReal_lt_top))).2
  simp only [markedBlock, finLift_coe, Auxiliary257.finset_vadd_eq_image]
  change ‖volumeBiasedComplex L β (fun _ C => finLift R C)‖ₑ ≤ _ ∧
    volumeBiasedComplex L β (fun _ C => finLift R C) = _
  rw [he]
  simp only [finLift_coe]
  constructor
  · rw [enorm_div_real _ (chi_pos hβ), chi_ofReal hβ]
    have hne (B : Finset Site) : rootedMass L β B ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.natCast_ne_top _)
    apply (ENNReal.div_le_div_right (eNorm_tsum_le_tsum_eNorm.trans
      ((tsum_congr fun B => by rw [eNorm_mul, enorm_real _ (hne B)]).le.trans hbound)) _).trans
    rw [mul_div_assoc, ENNReal.mul_div_cancel (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β))) hm.ne]
  · have hS : (∑' B : Finset Site, ∑' z : Site, rootProb L β B * ‖H (B.image (· + z))‖ₑ) < ⊤ := by
      calc
        _ ≤ ∑' B : Finset Site, ENNReal.ofReal (chiReal L β * A.card) *
            rootedMass L β B := by
          refine tsum_le_tsum fun B => ?_
          rw [ENNReal.tsum_mul_left]
          apply (mul_le_mul_right (shift_bound hL hβ g hg θ A B) _).trans_eq
          rw [ENNReal.ofReal_mul (mul_nonneg (chi_pos hβ).le (Nat.cast_nonneg A.card)), ENNReal.ofReal_natCast,
            rootedMass]
          ac_rfl
        _ < ⊤ := by rw [ENNReal.tsum_mul_left, root_mass_total hβ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm
    rw [← sum_shift_rooted L β H hS]
    let d := ((flowG L β ^ 2 * chiReal L β * A.card : ℝ) : ℂ)
    have hden : d * (chiReal L β : ℂ) = ((flowG L β ^ 2 * chiReal L β ^ 2 * A.card : ℝ) : ℂ) := by
      dsimp [d]; push_cast; ring
    rw [← hden, ← div_div]
    apply congrArg (fun v : ℂ => v / (chiReal L β : ℂ))
    rw [← tsum_div_eq (fun B => ((rootProb L β B).toReal : ℂ) *
      ∑' z, H (B.image (· + z))) d]
    refine tsum_congr fun B => ?_
    obtain rfl | hB := B.eq_empty_or_nonempty
    · simp [R, rootedMass, rootProb]
    have hb : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
    unfold R rootedMass
    simp only [H, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← show d = ((flowG L β ^ 2 : ℝ) : ℂ) * (chiReal L β : ℂ) * A.card by
      simp only [d, Complex.ofReal_mul, Complex.ofReal_natCast]]
    change ((rootProb L β B).toReal : ℂ) * B.card * ((∑' z, H (B.image (· + z))) /
      (d * B.card)) = ((rootProb L β B).toReal : ℂ) * (∑' z, H (B.image (· + z))) / d
    by_cases hd : d = 0
    · simp [hd]
    · field_simp

private theorem inner_formula (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactMultiplier) (hg : ∀ η E x y, ‖g η E x y‖ₑ ≤ 1)
    (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let B := markedBlock L β g
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      conj (X (cluster ω 0)) * B X (cluster ω 0)) (percolationMeasure L β) ∧
    clusterInner L β X (B X) =
      (∑' A : Finset Site, ((rootProb L β A).toReal : ℂ) * conj (X A) *
        ∑' C : Finset Site, ((shapeProb L β ∅ C * C.card).toReal : ℂ) *
          (markedContactKernel L β g A C * X C)) /
      ((flowG L β ^ 2 * chiReal L β ^ 3 : ℝ) : ℂ) := by
  intro X B
  have hd := block_formula hL hβ g hg θ
  obtain ⟨hi, he⟩ := weighted_data hβ (fun A => conj (X A) * B X A) (by
    apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (susceptibility_lt_top hβ)
      (ENNReal.ofReal_lt_top (r := (flowG L β ^ 2)⁻¹)))
    rw [← root_mass_total hβ, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
    rw [eNorm_mul, enorm_conj]
    apply le_trans _ (hd A).1
    apply mul_le_of_le_one_left'
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ _))
  refine ⟨by simp only [mul_assoc]; exact hi, he.trans ?_⟩
  rw [← tsum_div_eq, ← tsum_div_eq]
  refine tsum_congr fun A => ?_
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [rootedMass, rootProb, X, fourierMark]
  have ha : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp only [B, X, (hd A).2, rootedMass, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [← mul_div_assoc, ← mul_div_assoc, div_div]
  ring_nf
  field_simp

private abbrev SiteSet := Finset Site

private theorem moment_mono (U V : SiteSet) (h : U ⊆ V) (y : Site) :
    offMoment L β V 1 y ≤ offMoment L β U 1 y := by
  refine lintegral_mono fun ω => ?_
  have hs : clusterOff V ω y ⊆ clusterOff U ω y := by
    intro z hz
    refine ⟨fun hy => hz.1 (h hy), cluster_mono ?_ y hz.2⟩
    intro e
    by_cases he : ∃ a ∈ U, a ∈ e.1
    · have hv : ∃ a ∈ V, a ∈ e.1 := he.imp fun a ha => ⟨h ha.1, ha.2⟩
      simp [closeAt, he, hv]
    · simp only [closeAt, he, ite_false]; split <;> simp
  exact pow_le_pow_left' (ENat.toENNReal_le.mpr (encard_le_encard hs)) _

private theorem sum_prb (U : SiteSet) (x : {x : Site // x ∉ U}) (F : SiteSet → ℝ≥0∞) :
    (∑' A : Auxiliary270.ExteriorSet U, Auxiliary270.prb L β U x A * F A.val) =
      ∑' A, if x.val ∈ A then shapeProb L β U A * F A else 0 := by
  rw [← tsum_subtype_eq_of_support_subset (s := {A : SiteSet | Disjoint U A})
    (f := fun A => if x.val ∈ A then shapeProb L β U A * F A else 0) (by
      intro A ha
      by_contra hd
      exact ha (by simp [shapeProb_eq_zero (U := U) (A := A) (fun h => hd h.symm)]) )]
  refine tsum_congr fun A => ?_
  by_cases hx : x.val ∈ A.val
  · simp only [hx, ite_true, Auxiliary270.prb, Auxiliary270.clusterEvent, shapeProb, mem_shape_event hx,
      clusterOff_of_notMem x.property]
  · have he : Auxiliary270.clusterEvent U x A.val = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hx ?_
      exact show x.val ∈ (A.val : Set Site) from
        (show cluster (closeAt U ω) x.val = _ from hω) ▸ mem_cluster_self _ _
    simp [Auxiliary270.prb, he, hx]

private theorem deficit_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : SiteSet)
    (x : {x : Site // x ∉ U}) (y : Site) :
    ENNReal.ofReal (offDeficit L β U 1 1 x y) =
      ∑' A : SiteSet, if x.val ∈ A then shapeProb L β U A *
        (A.card * (offMoment L β U 1 y - offMoment L β (U ∪ A) 1 y)) else 0 := by
  have hi : Auxiliary270.CondInd L β := fun A x _ h => cluster_conditioning_indep L β A x h
  have hm : offMoment L β U 1 x =
      ∑' A : Auxiliary270.ExteriorSet U, Auxiliary270.prb L β U x A * A.val.card := by
    simpa only [offMoment, pow_one, clusterOff_of_notMem x.property, Auxiliary270.Fm,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
      Auxiliary270.lintegral_f_cluster hβ U x (fun K => (K.encard : ℝ≥0∞))
  have hd : Auxiliary271.Dis L β U 1 1 x y = ∑' A : Auxiliary270.ExteriorSet U,
      Auxiliary270.prb L β U x A * (A.val.card * offMoment L β (U ∪ A.val) 1 y) := by
    rw [Auxiliary271.Dis_decomp hβ hi U x 1 1 one_ne_zero one_ne_zero]
    refine tsum_congr fun A => ?_
    by_cases hx : x.val ∈ A.val
    · have hz (ω : Config) := clusterOff_of_mem (Finset.mem_union_right U hx) ω
      simp [Auxiliary271.Dis, Auxiliary271.Phi, hz, offMoment, Auxiliary270.restoredVolume, hx]
    · have he : Auxiliary270.clusterEvent U x A.val = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => hx ?_
        exact show x.val ∈ (A.val : Set Site) from
          (show cluster (closeAt U ω) x.val = _ from hω) ▸ mem_cluster_self _ _
      simp [Auxiliary270.prb, he]
  rw [Auxiliary271.offDeficit_eq, ← ENNReal.toReal_mul, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (Auxiliary47.offMoment_lt_top hβ _ _ _).ne
      (Auxiliary47.offMoment_lt_top hβ _ _ _).ne),
    ENNReal.ofReal_toReal (Auxiliary271.Dis_lt_top hβ U 1 1 le_rfl le_rfl x y).ne, ← sum_prb U x]
  apply ENNReal.sub_eq_of_eq_add
  · exact (Auxiliary271.Dis_lt_top hβ U 1 1 le_rfl le_rfl x y).ne
  rw [hm, hd, ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun A => ?_
  rw [← mul_add, ← mul_add, tsub_add_cancel_of_le (moment_mono U _ Finset.subset_union_left y),
    mul_assoc]

private noncomputable def j (L : ℕ) (E : SiteSet) (x : Site) :=
  ENNReal.ofReal (attachWeight L E x)

private theorem contract (E U : SiteSet)
    (h : E ⊆ U) (F : SiteSet → ℝ≥0∞) :
    (∑' x : {x : Site // x ∉ E}, j L E x *
      ∑' A : SiteSet, if x.val ∈ A then shapeProb L β U A * F A else 0) =
      ∑' A : SiteSet, shapeProb L β U A * F A * mergeRate L E A := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun A => ?_
  by_cases hd : Disjoint A U
  · rw [Auxiliary49.mergeRate_finite_left, tsum_subtype (A : Set Site) (fun x => ENNReal.ofReal (attachWeight L E x)),
      ← ENNReal.tsum_mul_left]
    erw [tsum_subtype {x : Site | x ∉ E} (fun x => j L E x * if x ∈ A then shapeProb L β U A * F A else 0)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · have hn : x ∉ E := fun he => Finset.disjoint_left.mp hd hx (h he)
      simp [hn, hx, j, mul_comm]
    · simp [Set.indicator_apply, hx]
  · simp [shapeProb_eq_zero hd]

private noncomputable def mass (L : ℕ) (β : ℝ≥0) (E U : SiteSet) :=
  ∑' A : SiteSet, shapeProb L β U A * A.card * mergeRate L E A

private theorem mass_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (E U : SiteSet)
    (h : E ⊆ U) :
    mass L β E U = ∑' x : {x : Site // x ∉ E}, j L E x * offMoment L β U 1 x := by
  rw [mass, ← contract E U h (fun A => A.card)]
  refine tsum_congr fun x => congrArg (_ * ·) ?_
  by_cases hx : x.val ∈ U
  · have hz (A : SiteSet) (ha : x.val ∈ A) : shapeProb L β U A = 0 :=
      shapeProb_eq_zero fun hd => Finset.disjoint_left.mp hd ha hx
    simp [offMoment, clusterOff_of_mem hx]
    exact fun A ha => Or.inl (hz A ha)
  · rw [← sum_prb U ⟨x.val, hx⟩ (fun A => A.card)]
    simpa only [offMoment, pow_one, clusterOff_of_notMem hx, Auxiliary270.Fm,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
      (Auxiliary270.lintegral_f_cluster hβ U ⟨x.val, hx⟩ (fun K => (K.encard : ℝ≥0∞))).symm

private theorem mass_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (E U : SiteSet) (h : E ⊆ U) :
    mass L β E U ≤ E.card * susceptibility L β := by
  rw [mass_eq hβ E U h]
  apply le_trans _ (mul_le_mul_left (Auxiliary47.attachWeight_tsum_le_card hL E) _)
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun x => mul_le_mul_right (Auxiliary47.offMoment_one_le_susceptibility L β U x) _

private noncomputable def gap (L : ℕ) (β : ℝ≥0) (A E : SiteSet) :=
  mass L β E E - mass L β E (E ∪ A)

private theorem gap_eq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A E : SiteSet) :
    gap L β A E = ∑' y : {y : Site // y ∉ E}, j L E y *
      (offMoment L β E 1 y - offMoment L β (E ∪ A) 1 y) := by
  apply ENNReal.sub_eq_of_eq_add
  · exact ((mass_le hL hβ E (E ∪ A) Finset.subset_union_left).trans_lt
      (ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ))).ne
  rw [mass_eq hβ E E le_rfl, mass_eq hβ E _ Finset.subset_union_left, ← tsum_add]
  exact tsum_congr fun y => by
    rw [← mul_add, tsub_add_cancel_of_le (moment_mono E _ Finset.subset_union_left y)]

private theorem boundary_sum (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hq : ∀ E x y, 0 ≤ offDeficit L β E 1 1 x y) (E : SiteSet) :
    ENNReal.ofReal (boundaryDeficit L β E 1 1) =
      ∑' A, edge L β E A * gap L β A E := by
  let I := {x : Site // x ∉ E}
  let w (x y : I) := attachWeight L E x * attachWeight L E y * offDeficit L β E 1 1 x y
  have hn (x y : I) : 0 ≤ w x y :=
    mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) (Auxiliary257.attachWeight_nonneg ..)) (hq ..)
  have hs (x : I) : Summable (w x) := summable_of_ne_finset_zero
    (s := Auxiliary47.attachCandidatesOff L E) (fun y hy => by
      simp [w, Auxiliary47.attachWeight_zero_of_notMem_off L E y hy])
  have ht : Summable (fun x => ∑' y, w x y) := summable_of_ne_finset_zero
    (s := Auxiliary47.attachCandidatesOff L E) (fun x hx => by
      simp [w, Auxiliary47.attachWeight_zero_of_notMem_off L E x hx])
  change ENNReal.ofReal (∑' x, ∑' y, w x y) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hn x)) ht]
  have he (x y : I) : ENNReal.ofReal (w x y) =
      j L E x * j L E y * ENNReal.ofReal (offDeficit L β E 1 1 x y) := by
    rw [show w x y = _ from rfl, ENNReal.ofReal_mul (mul_nonneg
      (Auxiliary257.attachWeight_nonneg ..) (Auxiliary257.attachWeight_nonneg ..)),
      ENNReal.ofReal_mul (Auxiliary257.attachWeight_nonneg ..)]
    rfl
  let F (A : SiteSet) := A.card * gap L β A E
  trans ∑' A, shapeProb L β E A * F A * mergeRate L E A
  · rw [← contract E E le_rfl]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (hn x) (hs x)]
    simp_rw [he, deficit_sum hβ E x, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hx : x.val ∈ A
    · simp only [hx, ite_true, F, gap_eq hL hβ, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by ac_rfl
    · simp [hx]
  · exact tsum_congr fun A => by unfold edge F; ac_rfl

private noncomputable def pairWeight (L : ℕ) (β : ℝ≥0) (A E : SiteSet) :=
  rootProb L β A * shapeProb L β A E * mergeRate L E A

private theorem flip (hL : 1 ≤ L) (F : SiteSet → SiteSet → ℝ≥0∞)
    (hF : ∀ A E z, F (A.image (· + z)) (E.image (· + z)) = F A E) :
    (∑' A, ∑' E, pairWeight L β A E * F A E) =
      ∑' E, rootProb L β E / E.card * ∑' A, edge L β E A * F A E := by
  let H (A E : SiteSet) :=
    shapeProb L β ∅ A * shapeProb L β A E * mergeRate L E A * F A E / E.card
  have h := reroot_pair_ennreal H (by
    intro A E z
    have h0 := shapeProb_shift L β ∅ A z
    simp only [Finset.image_empty] at h0
    simp only [H, h0, shapeProb_shift, Finset.coe_image, Auxiliary45.mergeRate_shift, hF,
      Finset.card_image_of_injective _ (add_left_injective z)])
  refine Eq.trans ?_ (h.trans ?_)
  · refine tsum_congr fun A => tsum_congr fun E => ?_
    rw [pairWeight, rootProb, rootProb_eq]
    obtain rfl | he := E.eq_empty_or_nonempty
    · simp [H]
    by_cases ha : 0 ∈ A
    · simp only [ha, ite_true, H, ENNReal.mul_div_cancel
        (show (E.card : ℝ≥0∞) ≠ 0 by exact_mod_cast he.card_pos.ne') (ENNReal.natCast_ne_top _)]
    · simp [ha]
  · refine tsum_congr fun E => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    rw [rootProb, rootProb_eq]
    by_cases he : 0 ∈ E
    · simp only [he, ite_true, H, pair_prob_swap hL β A E, edge, div_eq_mul_inv]
      ac_rfl
    · simp [he]

private theorem pair_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A, ∑' E, pairWeight L β A E * (E.card * susceptibility L β)) < ⊤ := by
  unfold pairWeight
  have he (A E : SiteSet) : rootProb L β A * shapeProb L β A E * mergeRate L E A *
      (E.card * susceptibility L β) = rootProb L β A * edge L β A E * susceptibility L β := by
    rw [edge, Auxiliary45.mergeRate_symm L (E : Set Site) A]; ac_rfl
  simp_rw [he, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top ?_ (susceptibility_lt_top hβ)
  refine (tsum_le_tsum fun A => mul_le_mul_right (edge_row_le hL β A) (rootProb L β A)).trans_lt ?_
  simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
  rw [show (∑' A, rootProb L β A * A.card) = susceptibility L β from root_mass_total hβ]
  exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) (susceptibility_lt_top hβ)

private theorem gap_formula (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hq : ∀ E x y, 0 ≤ offDeficit L β E 1 1 x y) :
    (∑' A, ∑' E, pairWeight L β A E * gap L β A E).toReal = lossQ L β := by
  have hs (E U : SiteSet) (z : Site) :
      mass L β (E.image (· + z)) (U.image (· + z)) = mass L β E U := by
    rw [mass, ← (Auxiliary93.translate z).tsum_eq]
    simp only [Auxiliary93.translate_apply, shapeProb_shift, Finset.card_image_of_injective _
      (add_left_injective z), Finset.coe_image, Auxiliary45.mergeRate_shift, mass]
  rw [flip hL _ (fun A E z => by simp only [gap, ← Finset.image_union, hs])]
  let F (K : Set Site) := ENNReal.ofReal (finLift (fun E => boundaryDeficit L β E 1 1) K) /
    (K.encard : ℝ≥0∞)
  have hf : AEMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
    let v : Option SiteSet → ℝ≥0∞ := fun a => a.elim 0 (fun A => F A)
    apply ((measurable_of_countable v).comp (Auxiliary45.measurable_finiteCluster 0)).aemeasurable.congr
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hw
    simp [v, Auxiliary45.finiteCluster, hw]
  have hn : ∀ᵐ ω ∂percolationMeasure L β, F (cluster ω 0) < ⊤ := by
    exact ae_of_all _ fun ω => ENNReal.div_lt_top ENNReal.ofReal_ne_top (by
      simp [(show (cluster ω 0).Nonempty from ⟨0, mem_cluster_self _ _⟩).ne_empty])
  trans (∫⁻ ω, F (cluster ω 0) ∂percolationMeasure L β).toReal
  · rw [lintegral_comp_cluster_eq_tsum hβ F]
    congr 1
    refine tsum_congr fun E => ?_
    simp only [F, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      boundary_sum hL hβ hq, rootProb, div_eq_mul_inv]
    ac_rfl
  · rw [← integral_toReal hf hn, lossQ, clusterAverageReal]
    apply integral_congr_ae
    filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hw
    rw [← hw.coe_toFinset]
    simp only [F, finLift_coe, ENNReal.toReal_div, ENNReal.toReal_ofReal
      (show 0 ≤ boundaryDeficit L β hw.toFinset 1 1 from tsum_nonneg fun _ => tsum_nonneg fun _ =>
        mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) (Auxiliary257.attachWeight_nonneg ..)) (hq ..))]

private noncomputable def overlap (L : ℕ) (β : ℝ≥0) (A E : SiteSet) :=
  ∑' C, edge L β E C * (1 - closedFactor L β E ((A : Set Site) ∩ C))

private theorem overlap_formula (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A, ∑' E, pairWeight L β A E * overlap L β A E).toReal /
      (flowG L β ^ 2 * chiReal L β ^ 3) = (boundaryMass L β).toReal := by
  have hd := mul_pos (sq_pos_of_pos (Auxiliary243.flowG_pos hL hβ)) (pow_pos (chi_pos hβ) 3)
  rw [flip hL _ (by
    intro A E z
    rw [overlap, ← (Auxiliary93.translate z).tsum_eq]
    simp only [Auxiliary93.translate_apply, edge_shift, closedFactor, Finset.coe_image,
      ← Set.image_inter (add_left_injective z), Auxiliary45.mergeRate_shift, overlap])]
  rw [← ENNReal.toReal_ofReal hd.le, ← ENNReal.toReal_div]
  congr 1
  rw [boundaryMass, boundary_atoms hβ, lintegral_sum_measure, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  let f := fun p : Triple => raw L β p / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) *
    (1 - closedFactor L β p.1 ((p.2.1 : Set Site) ∩ p.2.2))
  trans ∑' p, f p
  · rw [tsum_prod (f := fun E p => f (E,p))]
    refine tsum_congr fun E => ?_
    rw [tsum_prod (f := fun A C => f (E,A,C))]
    simp only [overlap, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun A => tsum_congr fun C => by unfold f raw; simp only [div_eq_mul_inv]; ac_rfl
  · refine tsum_congr fun p => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    · simp only [f, asBoundary, closedFactor, neg_mul, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
        ENNReal.ofReal_one]

private def cell (U A : SiteSet) : Set Config := {ω | (A : Set Site) ∈ clustersOff U ω}
private theorem cm (U A : SiteSet) : MeasurableSet (cell U A) :=
  Auxiliary45.measurableSet_mem_clustersOff U A

open Auxiliary150 (determined touching)

private theorem cd (U A : SiteSet) : determined (touching A \ touching U) (cell U A) := by
  obtain rfl | ha := A.eq_empty_or_nonempty
  · have he : cell U ∅ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨x, _, hx⟩
      have h := mem_cluster_self (closeAt U ω) x
      rw [← hx, Finset.coe_empty] at h
      exact h
    simp [he, determined]
  exact Auxiliary150.atom_determined U ⟨A, ha⟩

private theorem factor {S T : Set Bond} (hst : Disjoint S T) {P : Set Config}
    (hp : MeasurableSet P) (hpd : determined S P) (f : Config → ℝ≥0∞)
    (hf : Measurable f) (hd : ∀ ω η, (∀ e ∈ T, ω e = η e) → f ω = f η) :
    (∫⁻ ω in P, f ω ∂percolationMeasure L β) =
      percolationMeasure L β P * ∫⁻ ω, f ω ∂percolationMeasure L β := by
  have h := Auxiliary59.map_restrict_of_indep (percolationMeasure L β) P f hf fun E hE =>
    Auxiliary218.indep_percolation L β hst hp (hE.preimage hf) hpd
      (fun ω η h => show f ω ∈ E ↔ f η ∈ E by rw [hd ω η h])
  change (∫⁻ ω in P, id (f ω) ∂percolationMeasure L β) = _
  rw [← lintegral_map (f := id) measurable_id hf, h, lintegral_smul_measure,
    smul_eq_mul, lintegral_map measurable_id hf]
  rfl

private def localTest (E : SiteSet) (f : Config → ℝ≥0∞) :=
  Measurable f ∧ ∀ ω η : Config, (∀ e : Bond, (∀ x ∈ e.1, x ∈ E) → ω e = η e) → f ω = f η

private theorem measured (E U : SiteSet) {f : Config → ℝ≥0∞} (hf : localTest E f)
    (ω η : Config) (h : ∀ e ∈ touching E \ touching U, ω e = η e) :
    (cell U E).indicator f ω = (cell U E).indicator f η := by
  simp only [Set.indicator_apply, cd U E ω η h]
  split
  next he =>
    have hd := Auxiliary57.clustersOff_disjoint_seed U η he
    apply hf.2
    intro e hi
    obtain ⟨⟨a,b⟩, _⟩ := e
    exact h _ ⟨⟨a, hi a (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩,
      fun ⟨x,hx,hxe⟩ => Set.disjoint_left.mp hd (hi x hxe) hx⟩
  rfl

private theorem delete_test {E U : SiteSet} (hd : Disjoint E U)
    {f : Config → ℝ≥0∞} (hf : localTest E f) :
    (∫⁻ ω in cell ∅ E, f ω ∂percolationMeasure L β) =
      closedFactor L β E U * ∫⁻ ω in cell U E, f ω ∂percolationMeasure L β := by
  obtain rfl | hE := E.eq_empty_or_nonempty
  · have hz (U : SiteSet) : percolationMeasure L β (cell U ∅) = 0 := shapeProb_empty L β U
    simp [Measure.restrict_eq_zero.mpr (hz _)]
  have he : cell ∅ E = (Auxiliary150.contactEvent E U)ᶜ ∩ cell U E := by
    ext ω
    have h := Auxiliary150.atom_delete (A := ⟨E,hE⟩) (U := ∅) (V := U) (ω := ω)
      (by simpa using hd) disjoint_bot_right
    simpa only [Finset.empty_union, Auxiliary150.atom, cell, Set.mem_inter_iff,
      Set.mem_compl_iff, and_comm] using h
  have hs : Disjoint (Auxiliary150.contact E U) (touching E \ touching U) :=
    Set.disjoint_left.mpr fun e h h' => h'.2 (Auxiliary150.contact_subset_touching U E
      (by rwa [Auxiliary150.contact_comm]))
  rw [he, inter_comm, ← Measure.restrict_restrict (cm U E), ← lintegral_indicator (cm U E),
    factor hs (Auxiliary150.hit_measurable E U).compl (Auxiliary150.hit_determined E U).compl _
      (hf.1.indicator (cm U E)) (measured E U hf), Auxiliary150.no_hit_probability L β hd,
    lintegral_indicator (cm U E)]

private theorem cell_next {ω : Config} {U A : SiteSet} (ha : ω ∈ cell U A) (C : SiteSet) :
    ω ∈ cell (U ∪ A) C ↔ ω ∈ cell U C ∧ C ≠ A := by
  obtain ⟨x,hx,hA⟩ := ha
  have he (y : Site) (hy : y ∉ U) (hyA : y ∉ A) :
      cluster (closeAt (U ∪ A) ω) y = cluster (closeAt U ω) y := by
    rw [← Auxiliary270.closeAt_comp]
    apply Auxiliary270.closeAt_preserves_cluster
    intro z hz hzA
    have h' : z ∈ cluster (closeAt U ω) x := hA ▸ hzA
    have heq := (cluster_eq_of_mem hz).symm.trans (cluster_eq_of_mem h')
    exact hyA (show y ∈ (A : Set Site) from (heq.trans hA.symm) ▸ mem_cluster_self _ _)
  constructor
  · rintro ⟨y,hy,hyC⟩
    have ⟨hyU,hyA⟩ := not_or.mp (mt Finset.mem_union.mpr hy)
    exact ⟨⟨y,hyU,hyC.trans (he y hyU hyA)⟩, fun h =>
      hyA (h ▸ (show y ∈ (C : Set Site) from hyC.symm ▸ mem_cluster_self _ _))⟩
  · rintro ⟨⟨y,hy,hyC⟩,hne⟩
    have hh : y ∉ A := fun h => hne (Finset.coe_injective
      (hyC.trans ((cluster_eq_of_mem (show y ∈ cluster (closeAt U ω) x from hA ▸ h)).trans hA.symm)))
    exact ⟨y, by simp [hy, hh], hyC.trans (he y hy hh).symm⟩

private theorem joint_test (A E C : SiteSet) {f : Config → ℝ≥0∞} (hf : localTest E f) :
    (∫⁻ ω in (cell (E ∪ A) C ∩ cell ∅ A) ∩ cell A E, f ω ∂percolationMeasure L β) =
      shapeProb L β (E ∪ A) C * (shapeProb L β ∅ A *
        ∫⁻ ω in cell A E, f ω ∂percolationMeasure L β) := by
  have hs : Disjoint (touching C \ touching (E ∪ A)) (touching (E ∪ A)) :=
    Set.disjoint_left.mpr fun _ h => h.2
  have ht : Disjoint (touching A \ touching ∅) (touching E \ touching A) :=
    Set.disjoint_left.mpr fun _ h h' => h'.2 h.1
  rw [inter_comm, ← Measure.restrict_restrict (cm A E), ← lintegral_indicator (cm A E),
    inter_comm, ← Measure.restrict_restrict (cm ∅ A), ← lintegral_indicator (cm ∅ A),
    factor hs (cm _ _) (cd _ _) _ ((hf.1.indicator (cm _ _)).indicator (cm _ _)) ?_,
    lintegral_indicator (cm ∅ A), factor ht (cm _ _) (cd _ _) _
      (hf.1.indicator (cm _ _)) (measured E A hf), lintegral_indicator (cm A E)]
  · rfl
  · intro ω η h
    rw [Auxiliary150.touch_union] at h
    simp only [Set.indicator_apply, cd ∅ A ω η (fun e he => h e (Or.inr he.1))]
    split
    · exact measured E A hf ω η (fun e he => h e (Or.inl he.1))
    rfl

private theorem tilt_test (hL : 1 ≤ L) (A E C : SiteSet) {f : Config → ℝ≥0∞}
    (hf : localTest E f) :
    shapeProb L β ∅ C * (∫⁻ ω in cell (A ∪ C) E, f ω ∂percolationMeasure L β) =
      shapeProb L β E C * closedFactor L β E ((A : Set Site) ∩ C) *
        ∫⁻ ω in cell A E, f ω ∂percolationMeasure L β := by
  have hz (U : SiteSet) (h : ¬ Disjoint E U) :
      (∫⁻ ω in cell U E, f ω ∂percolationMeasure L β) = 0 := by
    rw [Measure.restrict_eq_zero.mpr (show percolationMeasure L β (cell U E) = 0 from
      shapeProb_eq_zero h), lintegral_zero_measure]
  by_cases ha : Disjoint E A
  · by_cases hc : Disjoint E C
    · have hu := Finset.disjoint_union_right.mpr ⟨ha, hc⟩
      have he := (delete_test (L := L) (β := β) ha hf).symm.trans (delete_test hu hf)
      rw [Finset.coe_union] at he
      rw [shapeProb_delete hL β hc.symm, Auxiliary45.mergeRate_symm L (C : Set Site) E]
      let k := closedFactor L β E A
      have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      suffices ∀ a b : ℝ≥0∞, k * a = k * b → a = b by
        apply this
        change closedFactor L β E A * (closedFactor L β E C * shapeProb L β E C * _) = _
        rw [show ∀ a b c d : ℝ≥0∞, a * (b * c * d) = a * b * c * d from
          fun _ _ _ _ => by ac_rfl, closedFactor_union_inter hL]
        change _ = closedFactor L β E A * _
        rw [show ∀ a b c d : ℝ≥0∞, a * (b * c * d) = b * c * (a * d) from
          fun _ _ _ _ => by ac_rfl, he]
        ac_rfl
      intro a b hab
      simpa only [← mul_assoc, ENNReal.inv_mul_cancel hk (show k ≠ ⊤ from ENNReal.ofReal_ne_top), one_mul] using congrArg (k⁻¹ * ·) hab
    · rw [hz _ (fun h => hc (Finset.disjoint_union_right.mp h).2),
        shapeProb_eq_zero (fun h => hc h.symm)]
      simp
  · rw [hz _ (fun h => ha (Finset.disjoint_union_right.mp h).1), hz _ ha]
    simp

private abbrev Test := Config → Set Site → Site → Site → ℝ≥0∞
private def Good (t : Test) := ∀ (E : SiteSet) x y,
  localTest E (fun ω => t ω E x y) ∧ ∀ ω, t ω E x y ≤ 1

private noncomputable def W (L : ℕ) (t : Test) (A C : SiteSet) (E : Set Site) (ω : Config) :=
  ∑' x : E, ∑' y : E, j L A x * j L C y * t ω E x y

private theorem W_local {t : Test} (ht : Good t) (A E C : SiteSet) :
    localTest E (W L t A C E) := by
  refine ⟨Measurable.tsum fun x => Measurable.tsum fun y =>
    (ht E x y).1.1.const_mul _, fun ω η h => ?_⟩
  exact tsum_congr fun x => tsum_congr fun y => congrArg (_ * ·) ((ht E x y).1.2 ω η h)

private theorem W_le {t : Test} (ht : Good t) (A E C : SiteSet) (ω : Config) :
    W L t A C E ω ≤ mergeRate L E A * mergeRate L E C := by
  rw [Auxiliary45.mergeRate_symm L (E : Set Site) A, Auxiliary45.mergeRate_symm L (E : Set Site) C,
    Auxiliary49.mergeRate_finite_left, Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun x => by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => mul_le_of_le_one_right' ((ht E x y).2 ω)

private noncomputable def score (L : ℕ) (β : ℝ≥0) (t : Test) (U A E C : SiteSet) :=
  ∫⁻ ω in cell U E, W L t A C E ω ∂percolationMeasure L β

private theorem score_le {t : Test} (ht : Good t) (U A E C : SiteSet) :
    score L β t U A E C ≤ shapeProb L β U E * mergeRate L E A * mergeRate L E C := by
  refine (lintegral_mono (W_le ht A E C)).trans_eq ?_
  rw [setLIntegral_const, mul_comm, mul_assoc]; rfl

private theorem score_mono (t : Test) (U A E : SiteSet) {C D : SiteSet} (h : C ⊆ D) :
    score L β t U A E C ≤ score L β t U A E D := by
  refine lintegral_mono fun ω => tsum_le_tsum fun x => tsum_le_tsum fun y =>
    mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Bridge.interaction_nonneg _ _

private theorem kernel_score (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {t : Test} (ht : Good t) (A C : SiteSet) :
    markedContactKernel L β (fun ω E x y => ((t ω E x y).toReal : ℂ)) A C =
      (((∑' E, score L β t (A ∪ C) A E C).toReal : ℝ) : ℂ) := by
  let U := A ∪ C
  let S (ω : Config) := ∑' E : SiteSet, (cell U E).indicator (W L t A C E) ω
  have hm (E : SiteSet) := (W_local (L := L) ht A E C).1.indicator (cm U E)
  have hsum : (∫⁻ ω, S ω ∂percolationMeasure L β) = ∑' E, score L β t U A E C := by
    unfold S
    rw [lintegral_tsum fun E => (hm E).aemeasurable]
    exact tsum_congr fun E => lintegral_indicator (cm U E) _
  have hn : (∫⁻ ω, S ω ∂percolationMeasure L β) ≠ ⊤ := by
    rw [hsum]
    have h := kernel_ne_top L β A C
    rw [kernel_expand hβ] at h
    refine ne_top_of_le_ne_top h (tsum_le_tsum fun E => (score_le ht U A E C).trans ?_)
    rw [Auxiliary45.mergeRate_symm L (E : Set Site) C, Auxiliary45.mergeRate_symm L (E : Set Site) A]
    rw [mul_assoc]
  rw [← hsum, ← integral_toReal (Measurable.tsum hm).aemeasurable
    (ae_lt_top (Measurable.tsum hm) hn), ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have hf (E : clustersOff U ω) : (E : Set Site).Finite := by
    obtain ⟨E, x, hx, rfl⟩ := E
    exact (hω x).subset (fun y hy => Auxiliary47.clusterOff_subset_cluster U ω x ⟨hx, hy⟩)
  have he : S ω = ∑' E : clustersOff U ω, W L t A C E ω := by
    let F (E : Set Site) := if E.Finite then W L t A C E ω else 0
    have h := Auxiliary45.tsum_clustersOff_eq_finset U ω F (fun E hn => ite_eq_right hn)
    simp only [Set.indicator_apply, F, hf, Finset.finite_toSet, ite_true] at h
    simpa only [S, cell, Set.indicator_apply, Set.mem_ofPred_eq] using h.symm
  change _ = ((S ω).toReal : ℂ)
  rw [he, ENNReal.tsum_toReal_eq, Complex.ofReal_tsum]
  · refine tsum_congr fun E => ?_
    let := (hf E).fintype
    have hd := Auxiliary57.clustersOff_disjoint_seed U ω E.property
    have heq (x y : Site) : t (closeAt U ω) E x y = t ω E x y := by
      rw [← (hf E).coe_toFinset]
      apply (ht _ x y).1.2
      intro e hi
      exact ite_eq_right (fun ⟨v,hv,hve⟩ => Set.disjoint_left.mp hd
        (by simpa using hi v hve) hv)
    have hn (x y : E.val) : j L A x * j L C y * t ω E x y ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          simpa only [(hf E).coe_toFinset] using (ht (hf E).toFinset x y).2 ω))
    dsimp [U] at heq
    rw [W, ENNReal.tsum_toReal_eq (fun x => by rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun y _ => hn x y)]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    rw [ENNReal.tsum_toReal_eq (hn x)]
    simp only [ENNReal.toReal_mul, j,
      ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..), Complex.ofReal_tsum, Complex.ofReal_mul, heq]
  · intro E
    have h := W_le (L := L) ht A (hf E).toFinset C ω
    rw [(hf E).coe_toFinset, Auxiliary45.mergeRate_symm L _ A, Auxiliary45.mergeRate_symm L _ C] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL _ _))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL _ _))) h

private theorem score_complement {t : Test} (ht : Good t) (A E C : SiteSet) :
    score L β t A A E C + score L β (fun ω K x y => 1 - t ω K x y) A A E C =
    shapeProb L β A E * mergeRate L E A * mergeRate L E C := by
  unfold score
  rw [← lintegral_add_left (W_local ht A E C).1]
  have he (ω : Config) :
      W L t A C E ω + W L (fun η K x y => 1 - t η K x y) A C E ω =
        mergeRate L E A * mergeRate L E C := by
    rw [Auxiliary45.mergeRate_symm L (E : Set Site) A, Auxiliary45.mergeRate_symm L (E : Set Site) C,
      Auxiliary49.mergeRate_finite_left, Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right, W, W, ← tsum_add]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    exact tsum_congr fun y => by rw [← mul_add, add_tsub_cancel_of_le ((ht E x y).2 ω), mul_one]; rfl
  simp_rw [he, setLIntegral_const]
  rw [mul_comm, mul_assoc]; rfl

end Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB.PathComparison
end Z6
end
