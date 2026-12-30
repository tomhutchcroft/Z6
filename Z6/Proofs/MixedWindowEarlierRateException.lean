module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry

import Z6.Proofs.MixedWindowEarlierRateExceptionAux
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Bridge.Law
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.MarkProfileDerivativeBoundsAux

/-!
# Earlier attachment rate on a mixed window

The fixed earlier observable has a subadditive cluster weight. The resulting opening inequality
and the attachment marginal bound its growth on the window.
-/

public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary836

private theorem offMoment_one_antitone (L : ℕ) (s : ℝ≥0) {A B : Finset Site}
    (hAB : A ⊆ B) (x : Site) (hx : x ∉ B) :
    offMoment L s B 1 x ≤ offMoment L s A 1 x := by
  simp only [offMoment, pow_one, clusterOff_of_notMem hx,
    clusterOff_of_notMem (fun ha => hx (hAB ha))]
  apply lintegral_mono
  intro ω
  refine ENat.toENNReal_le.mpr (Set.encard_le_encard (cluster_mono ?_ x))
  classical
  intro e
  by_cases h : ∃ a ∈ A, a ∈ e.1
  · have he : ∃ a ∈ B, a ∈ e.1 := by
      obtain ⟨a, ha, he⟩ := h
      exact ⟨a, hAB ha, he⟩
    simp only [closeAt, ite_eq_left h, ite_eq_left he, le_rfl]
  · simp only [closeAt, ite_eq_right h]
    split_ifs <;> simp

private theorem attachMoment_union_le (L : ℕ) (s : ℝ≥0) {A B : Finset Site}
    (hab : Disjoint A B) : attachMoment L s (A ∪ B) 1 ≤
      attachMoment L s A 1 + attachMoment L s B 1 := by
  classical
  let U := {x : Site // x ∉ A ∪ B}
  let F (V : Finset Site) (x : Site) :=
    ENNReal.ofReal (attachWeight L V x) * offMoment L s V 1 x
  have ha (x : U) : (x : Site) ∉ A := fun h => x.2 (Finset.mem_union_left _ h)
  have hb (x : U) : (x : Site) ∉ B := fun h => x.2 (Finset.mem_union_right _ h)
  have inj (V : Finset Site) (hV : ∀ x : U, (x : Site) ∉ V) :
      (∑' x : U, F V x) ≤ attachMoment L s V 1 :=
    tsum_comp_le_tsum_of_injective
      (f := fun x : U => (⟨(x : Site), hV x⟩ : {y : Site // y ∉ V}))
      (fun _ _ h => Subtype.ext (congrArg (fun t : {y : Site // y ∉ V} => t.val) h))
      (fun x : {y : Site // y ∉ V} => F V x)
  calc
    _ ≤ (∑' x : U, (F A x + F B x)) := by
      refine tsum_le_tsum fun x => ?_
      have hw (V : Finset Site) : 0 ≤ attachWeight L V x :=
        Finset.sum_nonneg fun a _ => Bridge.interaction_nonneg L _
      have he : attachWeight L (A ∪ B) x = attachWeight L A x + attachWeight L B x :=
        Finset.sum_union hab
      change F (A ∪ B) x ≤ _
      dsimp only [F]
      rw [he, ENNReal.ofReal_add (hw _) (hw _), add_mul]
      exact add_le_add
        (mul_le_mul_right (offMoment_one_antitone L s Finset.subset_union_left x x.2) _)
        (mul_le_mul_right (offMoment_one_antitone L s Finset.subset_union_right x x.2) _)
    _ = (∑' x : U, F A x) + (∑' x : U, F B x) := tsum_add
    _ ≤ _ := add_le_add (inj A ha) (inj B hb)

private theorem card_mul_attachRate {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L s)
    (A : Finset Site) : (A.card : ℝ) * attachRate L s 1 A =
      (attachMoment L s A 1).toReal / (flowG L s * chiReal L s) := by
  have hχ : 0 < chiReal L s := chiReal_pos (by simpa using hs)
  rw [attachRate, volumeMoment_one, ← chiReal_coe]
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp [attachMoment, attachWeight]
  · have ha' : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_ne_zero
    field_simp

private theorem excess_subadditive {L : ℕ} {s : ℝ≥0}
    (hL : 1 ≤ L) (hs : (s : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L s)
    (A B : Finset Site) (hab : Disjoint A B) :
    let f := fun K => max (attachRate L s 1 K - 3 / 2) 0
    ((A ∪ B).card : ℝ) * f (A ∪ B) ≤ A.card * f A + B.card * f B := by
  classical
  intro f
  have hχ : 0 < chiReal L s := chiReal_pos (by simpa using hs)
  have ht (K : Finset Site) : attachMoment L s K 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hs).ne)
      (Auxiliary49.attachMoment_one_le hL s K)
  have hi := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht A, ht B⟩)
    (attachMoment_union_le L s hab)
  rw [ENNReal.toReal_add (ht A) (ht B)] at hi
  have hm := div_le_div_of_nonneg_right hi (mul_nonneg hG.le hχ.le)
  rw [add_div, ← card_mul_attachRate hs hG, ← card_mul_attachRate hs hG,
    ← card_mul_attachRate hs hG] at hm
  have nonneg (K : Finset Site) : (0 : ℝ) ≤ K.card * f K :=
    mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  dsimp only [f]
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, max_le_iff]
  refine ⟨?_, add_nonneg (nonneg A) (nonneg B)⟩
  have ha := mul_le_mul_of_nonneg_left (le_max_left (attachRate L s 1 A - 3 / 2) 0)
    (Nat.cast_nonneg (α := ℝ) A.card)
  have hb := mul_le_mul_of_nonneg_left (le_max_left (attachRate L s 1 B - 3 / 2) 0)
    (Nat.cast_nonneg (α := ℝ) B.card)
  have hc : ((A ∪ B).card : ℝ) = A.card + B.card := by simp [Finset.card_union_of_disjoint hab]
  nlinarith only [ha, hb, hm, hc]

private theorem excess_bounds {L : ℕ} {s : ℝ≥0}
    (hL : 1 ≤ L) (hs : (s : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L s)
    (A : Finset Site) : 0 ≤ max (attachRate L s 1 A - 3 / 2) 0 ∧
      max (attachRate L s 1 A - 3 / 2) 0 ≤ (flowG L s)⁻¹ :=
  ⟨le_max_right _ _, max_le (by linarith [Auxiliary49.attachRate_one_le_inv_flowG hL hs hG A])
    (inv_nonneg.mpr hG.le)⟩

private theorem lift_bounds {f : Finset Site → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ B) (A : Set Site) : 0 ≤ finLift f A ∧ finLift f A ≤ B := by
  classical
  by_cases ha : A.Finite
  · simpa only [finLift, dite_eq_left ha] using hf ha.toFinset
  · simp [finLift, ha, hB]

private theorem rooted_integrable {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ A, ‖F A‖ ≤ C) :
    Integrable (fun q => F q.1) (rootedLaw L b) := by
  let _ := isProbabilityMeasure_rootedLaw hb
  exact Integrable.of_bound (hF.comp measurable_fst).aestronglyMeasurable C (ae_of_all _ fun q => hC q.1)

private theorem vbReal_rooted {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ A, ‖F A‖ ≤ C) :
    volumeBiasedReal L b F = ∫ q, F q.1 ∂rootedLaw L b := by
  let a := fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal
  have ha : Measurable a := measurable_encard_cluster.ennreal_toReal
  have hi : Integrable (fun ω => a ω * F (cluster ω 0)) (percolationMeasure L b) := by
    refine ((Auxiliary49.integrable_root_card hb).const_mul C).mono'
      (ha.mul (hF.comp (Bridge.measurable_cluster 0))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_mul_of_nonneg_left (hC _) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
  rw [volumeBiasedReal, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (rooted_integrable hb hF hC),
    Auxiliary257.lintegral_fst_rootedLaw hb (fun A => ENNReal.ofReal (F A)),
    Auxiliary257.lintegral_fst_rootedLaw hb (fun A => ENNReal.ofReal (-F A)), sub_div,
    volumeBiased, volumeBiased, ENNReal.toReal_div, ENNReal.toReal_div, chiReal_coe]
  congr 1 <;> congr 2 <;> apply lintegral_congr_ae <;>
    filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
  · rw [← mul_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]

private theorem volumeBiased_bounded {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ≥0∞} {C : ℝ≥0∞} (hC : ∀ A, F A ≤ C) :
    volumeBiased L b F ≤ C := by
  let _ := isProbabilityMeasure_rootedLaw hb
  rw [← Auxiliary257.lintegral_fst_rootedLaw hb F]
  exact (lintegral_mono (fun q : Set Site × Site => hC q.1)).trans_eq (by simp)

private theorem vb_finLift_nonneg {L : ℕ} {b : ℝ≥0} {f : Finset Site → ℝ}
    (hf : ∀ A, 0 ≤ f A) : 0 ≤ volumeBiasedReal L b (finLift f) := by
  refine div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg ?_) ENNReal.toReal_nonneg
  classical
  unfold finLift
  split_ifs
  · exact hf _
  · rfl

private theorem initial_excess_bound {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (hm : volumeBiasedReal L s (finLift (attachRate L s 1)) = 1)
    (he : eta1 L s ≠ ⊤) :
    volumeBiasedReal L s (finLift (fun A => max (attachRate L s 1 A - 3 / 2) 0)) ≤
      (eta1 L s).toReal := by
  classical
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hs _ (fun A => by by_cases ha : A.Finite <;> simp [finLift, ha])]
  apply ENNReal.toReal_mono he
  rw [eta1, hm]
  refine Auxiliary214.volumeBiased_mono _ _ fun A => ?_
  by_cases ha : A.Finite
  · simp only [finLift, dite_eq_left ha]
    apply ENNReal.ofReal_le_ofReal
    exact max_le (by nlinarith [sq_nonneg (attachRate L s 1 ha.toFinset - 3 / 2)]) (sq_nonneg _)
  · simp [finLift, ha]

private theorem exceptional_le {L : ℕ} {s b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {C : ℝ}
    (hC : ∀ A, max (attachRate L s 1 A - 3 / 2) 0 ≤ C) (hC0 : 0 ≤ C) :
    volumeBiased L b (finLift fun A => if 2 < attachRate L s 1 A then 1 else 0) ≤
      ENNReal.ofReal (2 * volumeBiasedReal L b
        (finLift fun A => max (attachRate L s 1 A - 3 / 2) 0)) := by
  classical
  let f := fun A => max (attachRate L s 1 A - 3 / 2) 0
  have hF := lift_bounds hC0 fun A => ⟨le_max_right _ _, hC A⟩
  have hfin : volumeBiased L b (fun A => ENNReal.ofReal (finLift f A)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (volumeBiased_bounded hb fun A => ENNReal.ofReal_le_ofReal (hF A).2)
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hb _ (fun A => (hF A).1),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_ofNat]
  calc
    _ ≤ volumeBiased L b (fun A => 2 * ENNReal.ofReal (finLift f A)) := by
      apply Auxiliary214.volumeBiased_mono
      intro A
      by_cases hA : A.Finite
      · simp only [finLift, dite_eq_left hA]
        split_ifs with h
        · have hf : (1 / 2 : ℝ) ≤ f hA.toFinset := by
            exact (by linarith : (1 / 2 : ℝ) ≤ attachRate L s 1 hA.toFinset - 3 / 2).trans
              (le_max_left _ _)
          have ht := ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 2 * f hA.toFinset by linarith)
          simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using ht
        · exact zero_le
      · simp [finLift, hA]
    _ = _ := Auxiliary214.volumeBiased_const_mul' L b 2 (by simp) _

-- The exterior vertices are grouped by their cluster.
private theorem cluster_eq_iff_mem (ω : (Bond → Bool)) (a b : Site) :
    cluster ω b = cluster ω a ↔ b ∈ cluster ω a :=
  ⟨fun h => h ▸ mem_cluster_self ω b, cluster_eq_of_mem⟩

private def clusterOutsideEquiv (ω : (Bond → Bool)) (a : Site) :
    (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω a}, B.1) ≃
      {b : Site // b ∉ cluster ω a} where
  toFun p := ⟨p.2.1, fun h => p.1.2.2 (by
    rcases p.1.2.1 with ⟨b, hb⟩
    exact hb ▸ ((cluster_eq_of_mem (hb.symm ▸ p.2.2)).symm.trans
      ((cluster_eq_iff_mem ω a p.2.1).2 h)))⟩
  invFun b := ⟨⟨cluster ω b, ⟨b, rfl⟩, fun h => b.2 ((cluster_eq_iff_mem ω a b).1 h)⟩,
    ⟨b, mem_cluster_self ω b⟩⟩
  left_inv p := by
    rcases p with ⟨⟨B, ⟨x, rfl⟩, hB⟩, ⟨b, hb⟩⟩
    apply Sigma.subtype_ext
    · exact Subtype.ext (cluster_eq_of_mem hb)
    · rfl
  right_inv _ := rfl

private theorem sum_cluster_edges (L : ℕ) (f : Set Site → Set Site → ℝ≥0∞)
    (ω : (Bond → Bool)) (x : Site) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x},
      Auxiliary2965.size B.1 * mergeRate L (cluster ω x) B * f (cluster ω x) B) =
    ∑' a : cluster ω x, ∑' b : {b : Site // b ∉ cluster ω x},
      Auxiliary2965.rate L a b * Auxiliary2965.size (cluster ω b) * f (cluster ω x) (cluster ω b) := by
  conv_lhs =>
    enter [1, B]
    rw [mergeRate, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [tsum_comm (f := fun (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x})
    (a : cluster ω x) =>
      Auxiliary2965.size B.1 * (∑' b : B.1, Auxiliary2965.rate L a b) * f (cluster ω x) B)]
  refine tsum_congr fun a => ?_
  rw [← (clusterOutsideEquiv ω x).tsum_eq, tsum_sigma']
  refine tsum_congr fun B => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  have hB : cluster ω b = B.1 := by
    rcases B.2.1 with ⟨u, hu⟩
    exact (cluster_eq_of_mem (hu.symm ▸ b.2)).trans hu
  change _ = Auxiliary2965.rate L a b * Auxiliary2965.size (cluster ω b) * f (cluster ω x) (cluster ω b)
  rw [hB]
  ac_rfl

private noncomputable def markedRows (L : ℕ) (F : Set Site → ℝ≥0∞)
    (ω : Bond → Bool) :=
  ∑' a : Site, ∑' b : Site, Auxiliary2965.pairRow L (fun _ B => F B) ω 0 a b

private theorem markedRows_measurable (L : ℕ) {F : Set Site → ℝ≥0∞} (hF : Measurable F) :
    Measurable (markedRows L F) := by
  classical
  apply Measurable.tsum fun a => Measurable.tsum fun b => ?_
  unfold Auxiliary2965.pairRow
  exact ((measurable_const.mul (Auxiliary2965.measurable_size b)).mul
    (hF.comp (Bridge.measurable_cluster b))).ite
    ((Auxiliary2965.measurable_mem 0 a).inter (Auxiliary2965.measurable_mem 0 b).compl) measurable_const

private theorem markedRows_eq_exterior (L : ℕ) (F : Set Site → ℝ≥0∞) (ω : Bond → Bool) :
    markedRows L F ω = ∑' a : cluster ω 0, ∑' b : {b : Site // b ∉ cluster ω 0},
      Auxiliary2965.rate L a b * Auxiliary2965.size (cluster ω b) * F (cluster ω b) := by
  classical
  let g (a b : Site) := Auxiliary2965.rate L a b * Auxiliary2965.size (cluster ω b) * F (cluster ω b)
  change _ = ∑' a : cluster ω 0, ∑' b : ↥((cluster ω 0)ᶜ), g a b
  rw [tsum_subtype (cluster ω 0) (fun a => ∑' b : ↥((cluster ω 0)ᶜ), g a b)]
  unfold markedRows
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ cluster ω 0
  · rw [Set.indicator_of_mem ha, tsum_subtype (cluster ω 0)ᶜ (g a)]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ cluster ω 0 <;> simp [Auxiliary2965.pairRow, ha, hb, g]
  · simp [Auxiliary2965.pairRow, ha]

private theorem markedRows_eq_bracket {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ≥0∞) :
    (∫⁻ ω, markedRows L F ω ∂percolationMeasure L b) = rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * F B) := by
  unfold rootBracket
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  let A := cluster ω 0
  change markedRows L F ω = (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
    Auxiliary2965.size A * Auxiliary2965.size B.1 * mergeRate L A B * F B) / Auxiliary2965.size A
  simp_rw [mul_assoc (Auxiliary2965.size A)]
  rw [ENNReal.tsum_mul_left, div_eq_mul_inv, mul_comm (Auxiliary2965.size A), mul_assoc,
    ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, mul_one,
    sum_cluster_edges L (fun _ B => F B), markedRows_eq_exterior]

private theorem opening_upper {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : Finset Site → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ C)
    (hsub : ∀ A B : Finset Site, Disjoint A B →
      ((A ∪ B).card : ℝ) * f (A ∪ B) ≤ A.card * f A + B.card * f B) :
    let F := fun A => ENNReal.ofReal (finLift f A)
    let g := fun A : Set Site => (A.encard : ℝ≥0∞).toReal * finLift f A
    ∃ D, HasDerivWithinAt (fun t : ℝ => ∫ ω, g (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      D (Ici 0) (b : ℝ) ∧ D ≤ (∫⁻ ω, markedRows L F ω ∂percolationMeasure L b).toReal := by
  classical
  intro F g
  let μ := PercLib.Probability.prodBernoulli
    (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b)
  let U := markedRows L F
  have hm : Measurable g := Bridge.measurable_coe_encard.ennreal_toReal.mul (Auxiliary52.meas_finLift _)
  have hg (A : Set Site) (hA : A.Finite) : ‖g A‖ₑ ≤ ENNReal.ofReal C * (A.encard : ℝ≥0∞) := by
    have hA' : (A.encard : ℝ≥0∞) ≠ ⊤ := ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hA)
    change ‖(A.encard : ℝ≥0∞).toReal * finLift f A‖ₑ ≤ _
    rw [eNorm_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hA', Real.eNorm_eq_ofReal (lift_bounds hC hf A).1,
      mul_comm (A.encard : ℝ≥0∞)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (lift_bounds hC hf A).2) _
  have hp : MeasurePreserving Bridge.toBondConfig μ (percolationMeasure L b) :=
    ⟨Bridge.measurable_toBondConfig, (Bridge.percolationMeasure_eq_map L b).symm⟩
  have hUm : Measurable U := markedRows_measurable L (ENNReal.measurable_ofReal.comp (Auxiliary52.meas_finLift _))
  have hUf : (∫⁻ ω, U ω ∂percolationMeasure L b) < ⊤ := by
    have hpt (ω : Bond → Bool) : U ω ≤ ENNReal.ofReal C *
        ∑' a : Site, ∑' x : Site, Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a x := by
      change (∑' a, ∑' x, Auxiliary2965.pairRow L (fun _ B => F B) ω 0 a x) ≤ _
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => tsum_le_tsum fun x => ?_
      unfold Auxiliary2965.pairRow
      split_ifs
      · calc
          _ ≤ (Auxiliary2965.rate L a x * Auxiliary2965.size (cluster ω x)) * ENNReal.ofReal C :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal (lift_bounds hC hf (cluster ω x)).2) _
          _ = _ := by rw [mul_one, mul_comm]
      · simp
    refine (lintegral_mono hpt).trans_lt ?_
    have h1 : Measurable (markedRows L (fun _ => 1)) := markedRows_measurable L measurable_const
    change (∫⁻ ω, ENNReal.ofReal C * markedRows L (fun _ => 1) ω ∂percolationMeasure L b) < ⊤
    rw [lintegral_const_mul _ h1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Auxiliary2965.mergerRows_lt_top hL hb)
  have hUv := hp.lintegral_comp hUm
  have hUvfin := hUv.trans_lt hUf
  refine ⟨_, rooted_opening_derivative hL hb hm ENNReal.ofReal_ne_top hg, ?_⟩
  rw [← hUv]
  have hmeas : Measurable (fun v => U (Bridge.toBondConfig v)) := hUm.comp hp.measurable
  rw [← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hUvfin.ne)]
  obtain ⟨hi, ha⟩ := opening_integrable hL hb hm ENNReal.ofReal_ne_top hg
  apply integral_mono_ae hi
    (integrable_toReal_of_lintegral_ne_top (hUm.comp hp.measurable).aemeasurable hUvfin.ne)
  filter_upwards [ha, ae_lt_top (hUm.comp hp.measurable) hUvfin.ne] with v hv hvU
  let ω := Bridge.toBondConfig v
  obtain ⟨A, hA⟩ := (hv.1 0).exists_finset_coe
  have hA' : cluster ω 0 = (A : Set Site) := (Bridge.cluster_toBondConfig v 0).trans hA.symm
  let I := A × ↥((A : Set Site)ᶜ)
  let u (p : I) := Auxiliary2965.rate L p.1 p.2 * Auxiliary2965.size (cluster ω p.2) * F (cluster ω p.2)
  have hrow : U ω = ∑' p : I, u p := by
    change markedRows L F ω = _
    rw [markedRows_eq_exterior, hA']
    exact (tsum_prod' (f := u)).symm
  change U ω < ⊤ at hvU
  rw [hrow] at hvU
  obtain ⟨he, hl⟩ := boundary_opening v L g A hA.symm hv.2
  change (∑' e, openDelta L g v e) ≤ (U ω).toReal
  rw [he, hrow, ENNReal.tsum_toReal_eq (fun p => ne_top_of_le_ne_top hvU.ne (le_tsum u p))]
  refine hl.tsum_le_tsum ?_ (ENNReal.summable_toReal hvU.ne)
  rintro ⟨a, x⟩
  obtain ⟨B, hB⟩ := (hv.1 x).exists_finset_coe
  have hB' : cluster ω x = (B : Set Site) := (Bridge.cluster_toBondConfig v x).trans hB.symm
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun z hzA hzB => ?_
    exact Auxiliary49.cluster_disjoint_of_root_cluster_eq ω A hA' x.2 (hB'.symm ▸ hzB) hzA
  simp only [u, Auxiliary2965.rate, Auxiliary2965.size, ← hB, hB', F, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Bridge.interaction_nonneg _ _), finLift_coe,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_ofReal (hf B).1, mul_assoc, ← Finset.coe_union]
  refine mul_le_mul_of_nonneg_left ?_ (Bridge.interaction_nonneg _ _)
  simpa only [g, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hf B).1] using
    (sub_le_iff_le_add.mpr ((hsub A B hd).trans_eq (add_comm _ _)))

private theorem excess_step {L : ℕ} (hL : 1 ≤ L) {s b : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (hGs : 0 < flowG L s)
    (hmean : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    (hχd : HasDerivWithinAt (chiReal L) (flowG L b * chiReal L b ^ 2) (Ici 0) (b : ℝ))
    (hMarg : ∀ F : Set Site → ℝ≥0∞, (∀ z A, F ((· + z) '' A) = F A) →
      rootBracket L b (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * F B) =
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2) *
        volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) * F A)) :
    let f := fun A => max (attachRate L s 1 A - 3 / 2) 0
    let Y := fun t : ℝ => volumeBiasedReal L t.toNNReal (finLift f)
    let v := finLift (fun A => (attachRate L b 1 A - 1) * f A)
    Integrable (fun q => v q.1) (rootedLaw L b) ∧
      DifferentiableWithinAt ℝ Y (Ici 0) b ∧ timeDeriv L Y b ≤ volumeBiasedReal L b v ∧
      volumeBiasedReal L b v ≤ Real.sqrt ((eta1 L b).toReal * Y b / flowG L s) := by
  classical
  intro f Y v
  let _ := isProbabilityMeasure_rootedLaw hb
  let w := finLift f
  let R := finLift (attachRate L b 1)
  let u := fun A => |R A - 1|
  let C := (flowG L s)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr hGs.le
  have hw := lift_bounds hC (excess_bounds hL hs hGs)
  have hwM : Measurable w := Auxiliary52.meas_finLift _
  have hG := Auxiliary49.flowG_pos_of_mean_one hb hmean
  have hR := Auxiliary49.finLift_attachRate_one_bounds hL hb hG
  have hRM : Measurable R := Auxiliary52.meas_finLift _
  have huM : Measurable u := (hRM.sub_const 1).abs
  have hu A : ‖u A‖ ≤ (flowG L b)⁻¹ + 1 := by
    change ‖|R A - 1|‖ ≤ _
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc
      _ ≤ |R A| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (hR A).1, abs_one]
        exact add_le_add_left (hR A).2 _
  have hW A : ‖w A‖ ≤ C := by
    rw [Real.norm_of_nonneg (hw A).1]
    exact (hw A).2
  have hv A : v A = (R A - 1) * w A := by
    by_cases hA : A.Finite <;> simp [v, R, w, finLift, hA]
  have hvM : Measurable v := by
    convert (hRM.sub_const 1).mul hwM using 1
    exact funext hv
  have hvb A : ‖v A‖ ≤ ((flowG L b)⁻¹ + 1) * C := by
    rw [hv, norm_mul, Real.norm_eq_abs (R A - 1)]
    exact mul_le_mul (by simpa [u] using hu A) (hW A) (norm_nonneg _) (by positivity)
  have hV := vbReal_rooted hb hvM hvb
  have hW' := vbReal_rooted hb hwM hW
  have hRW A : ‖R A * w A‖ ≤ (flowG L b)⁻¹ * C := by
    rw [norm_mul, Real.norm_of_nonneg (hR A).1]
    exact mul_le_mul (hR A).2 (hW A) (norm_nonneg _) (inv_nonneg.mpr hG.le)
  have hRV := vbReal_rooted hb (F := fun A => R A * w A) (hRM.mul hwM) hRW
  have hVeq : volumeBiasedReal L b v = volumeBiasedReal L b (fun A => R A * w A) - Y b := by
    rw [hV, hRV, show Y b = volumeBiasedReal L b w by simp [Y, w], hW',
      ← integral_sub (rooted_integrable hb (F := fun A => R A * w A) (hRM.mul hwM) hRW) (rooted_integrable hb hwM hW)]
    congr 1
    ext q
    rw [hv, sub_mul, one_mul]
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  obtain ⟨D, hD, hDu⟩ := opening_upper hL hb f hC (excess_bounds hL hs hGs)
    (excess_subadditive hL hs hGs)
  rw [markedRows_eq_bracket hb, hMarg (fun A => ENNReal.ofReal (finLift f A)) (fun z A => congrArg ENNReal.ofReal (excess_shift L s z A)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ flowG L b * chiReal L b ^ 2),
    ← show volumeBiasedReal L b (fun A => R A * w A) =
      (volumeBiased L b (fun A => ENNReal.ofReal (R A) * ENNReal.ofReal (w A))).toReal by
        rw [Auxiliary49.volumeBiasedReal_eq_toReal hb _ (fun A => mul_nonneg (hR A).1 (hw A).1)]
        simp only [ENNReal.ofReal_mul (hR _).1, R, w]
        rfl] at hDu
  have hY : HasDerivWithinAt Y ((D * chiReal L b -
      (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * w (cluster ω 0) ∂percolationMeasure L b) *
        (flowG L b * chiReal L b ^ 2)) / chiReal L b ^ 2) (Ici 0) (b : ℝ) := by
    have hd := hD.div hχd hχ.ne'
    rw [Real.toNNReal_coe] at hd
    refine hd.congr (fun x _ => ?_) ?_ <;>
      simp only [Pi.div_apply, Y, volumeBiasedReal, chiReal, Real.toNNReal_coe]
  refine ⟨rooted_integrable hb hvM hvb, hY.differentiableWithinAt, ?_, ?_⟩
  · rw [hVeq, timeDeriv_eq _ b.coe_nonneg (by simpa using hb),
      hY.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)]
    have he : Y b = (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * w (cluster ω 0)
        ∂percolationMeasure L b) / chiReal L b := by simp [Y, w, volumeBiasedReal]
    rw [he]
    have hDb := (div_le_iff₀ (mul_pos hG (sq_pos_of_pos hχ))).mpr (hDu.trans_eq (mul_comm _ _))
    calc
      _ = D / (flowG L b * chiReal L b ^ 2) - _ := by field_simp
      _ ≤ _ := sub_le_sub_right hDb _
  · let μ := rootedLaw L b
    let U := fun p : Set Site × Site => u p.1
    let W := fun p : Set Site × Site => w p.1
    have hui : MemLp U (ENNReal.ofReal 2) μ :=
      MemLp.of_bound (huM.comp measurable_fst).aestronglyMeasurable _ (ae_of_all _ fun p => hu p.1)
    have hwi : MemLp W (ENNReal.ofReal 2) μ :=
      MemLp.of_bound (hwM.comp measurable_fst).aestronglyMeasurable _ (ae_of_all _ fun p => hW p.1)
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all μ fun p => abs_nonneg (R p.1 - 1))
      (ae_of_all μ fun p => (hw p.1).1) hui hwi
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
    have hU2 : (∫ p, U p ^ 2 ∂μ) = (eta1 L b).toReal := by
      rw [← vbReal_rooted hb (huM.pow_const 2) (C := ((flowG L b)⁻¹ + 1)^2)
        (fun A => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hu A) _),
        Auxiliary49.volumeBiasedReal_eq_toReal hb _ (fun _ => sq_nonneg _), eta1, hmean]
      congr 1
      apply Auxiliary257.volumeBiased_congr hb
      intro A hA _
      obtain ⟨A, rfl⟩ := hA.exists_finset_coe
      simp [u, R, finLift_coe, sq_abs]
    have hW2 : (∫ p, W p ^ 2 ∂μ) ≤ C * Y b := by
      rw [show Y b = volumeBiasedReal L b w by simp [Y, w], hW', ← integral_const_mul]
      apply integral_mono ((show MemLp W 2 μ by simpa using hwi).integrable_sq)
        ((rooted_integrable hb hwM hW).const_mul C)
      exact fun p => by dsimp [W]; nlinarith [mul_nonneg (hw p.1).1 (sub_nonneg.mpr (hw p.1).2)]
    rw [hV]
    calc
      _ ≤ ∫ p, U p * W p ∂μ := integral_mono (rooted_integrable hb hvM hvb)
        ((show MemLp U 2 μ by simpa using hui).integrable_mul (show MemLp W 2 μ by simpa using hwi)) (fun p => by
          rw [hv]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (hw p.1).1)
      _ ≤ _ := hcs.trans (by
        change Real.sqrt (∫ p, U p ^ 2 ∂μ) * Real.sqrt (∫ p, W p ^ 2 ∂μ) ≤ _
        rw [hU2, ← Real.sqrt_mul ENNReal.toReal_nonneg]
        apply Real.sqrt_le_sqrt
        have := mul_le_mul_of_nonneg_left hW2 (ENNReal.toReal_nonneg (a := eta1 L b))
        rw [div_eq_mul_inv, mul_assoc, mul_comm (Y b) (flowG L s)⁻¹]
        exact this)

end Z6.Auxiliary836

namespace Z6
open Auxiliary836
universe u

set_option linter.unusedVariables false in
theorem mixed_window_earlier_rate_exception_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type u) (instF : Fintype Λ) (instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
      (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π => (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L), (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A => ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) - ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A => ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) - ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧ (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B * f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A => ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B * f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧ vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T → (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧ flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧ |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs → flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt → flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧ |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧ c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A => ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ => (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ, Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ → susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤ ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂), ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    let Gs := flowG L βs
    let D := attachRate L βs 1
    let f A := max (D A - 3 / 2) 0
    let Y (b : ℝ) := volumeBiasedReal L b.toNNReal (finLift f)
    Y βs ≤ C * (eta1 L βs).toReal ∧
    (∀ b ∈ Set.Icc βs β,
      let v := finLift (fun A => (attachRate L b 1 A - 1) * f A)
      Integrable (fun q => v q.1) (rootedLaw L b) ∧
      DifferentiableWithinAt ℝ Y (Set.Ici 0) b ∧
      timeDeriv L Y b ≤ volumeBiasedReal L b v ∧
      volumeBiasedReal L b v ≤ Real.sqrt ((eta1 L b).toReal * Y b / Gs)) ∧
    volumeBiased L β (finLift fun A => if 2 < D A then 1 else 0) ≤
      ENNReal.ofReal (C * (1 + h) ^ 2 * d / flowG L β) := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, N, window⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  refine ⟨16, by norm_num, max N 1, ?_⟩
  intro L hL T history s t hst ht ht₀ htT h d hlog Gs D f Y
  have hL₁ : 1 ≤ L := (le_max_right N 1).trans hL
  have hafter := (window L ((le_max_left N 1).trans hL) T history).2
  obtain ⟨_, _, hmono, hclose, v, hvt, hv, hvtime⟩ := hafter.1 t ht ht₀ htT
  have hlog' : h ≤ (1 / 2 : ℝ) * Real.log (1 / d) := by linarith only [hlog]
  have hs₀ : entryS0 L / 2 ≤ flowTime L s := by linarith only [hv, hvtime, hlog']
  have sub {b : ℝ≥0} (hb : b ≤ t) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt ht
  have hs := sub hst.le
  have time_mono {a b : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t) :
      flowTime L a ≤ flowTime L b := Auxiliary269.time_mono hab (susceptibility_lt_top (sub hbt)).ne
  have hh : 0 ≤ h := sub_nonneg.mpr (time_mono hst.le le_rfl)
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith [(hafter.2 t ht (hs₀.trans
    (time_mono hst.le le_rfl)) htT).1]) (by simpa using ht)
  have eta_bound (b : ℝ≥0) (hb : b ∈ Icc s t) : eta1 L b ≤ ENNReal.ofReal (2 * d) := by
    have htb := time_mono hb.2 le_rfl
    have hsb := time_mono hb.1 hb.2
    have hl := (hclose b hb.2 (show flowTime L t - flowTime L b ≤ _ by
      linarith only [hlog', hsb])).1
    have he := (history.1.2.2.2 b b.coe_nonneg (by simpa using sub hb.2) (hs₀.trans hsb)
      (htb.trans htT)).2.2.2.1
    rw [Real.toNNReal_coe] at he
    exact le_self_add.trans (le_self_add.trans (he.trans (ENNReal.ofReal_le_ofReal hl)))
  have eta_real (b : ℝ≥0) (hb : b ∈ Icc s t) : (eta1 L b).toReal ≤ 2 * d := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * d)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eta_bound b hb)
  have hmean (b : ℝ≥0) (hb : b ≤ t) := (h_moment_generator L hL₁ b (sub hb)).2.1
  have hG (b : ℝ≥0) (hb : b ≤ t) := Auxiliary49.flowG_pos_of_mean_one (sub hb) (hmean b hb)
  have hGt := hG t le_rfl
  have hGs := hG s hst.le
  have hGt₁ := Auxiliary103.flowG_le_one hL₁ ht hGt (hmean t le_rfl)
  have hratio : flowG L t ≤ 2 * Gs := by
    by_cases hs' : entryS0 L ≤ flowTime L s
    · linarith [(hmono s hst.le hs').1]
    · linarith [(history.2 s hs hs₀ (le_of_not_ge hs')).1]
  have chiD (b : ℝ≥0) (hb : b ≤ t) :
      HasDerivWithinAt (chiReal L) (flowG L b * chiReal L b ^ 2) (Ici 0) b := by
    have hdχ := (attachment_normalization_of_inputs h_merger_generator_deriv
      (fun L b A x E hE => cluster_conditioning_indep L b A x (E := E) hE) hL₁ (sub hb)).2.1
    refine hdχ.congr_deriv ?_
    rw [flowG, hdχ.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg),
      div_mul_cancel₀ _ (pow_ne_zero _ (chiReal_pos (by simpa using sub hb)).ne')]
  have hstep (b : ℝ≥0) (hb : b ∈ Icc s t) :=
    excess_step hL₁ hs (sub hb.2) hGs (hmean b hb.2) (chiD b hb.2)
      (h_moment_generator L hL₁ b (sub hb.2)).2.2.2.1
  have hYs : Y s ≤ (eta1 L s).toReal := by
    simpa only [Y, f, D, Real.toNNReal_coe] using initial_excess_bound hs (hmean s hst.le)
      ((eta_bound s ⟨le_rfl, hst.le⟩).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hYs.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg (by norm_num : (1 : ℝ) ≤ 16)),
    hstep, ?_⟩
  have hY₀ (b : ℝ) : 0 ≤ Y b := vb_finLift_nonneg (fun A => le_max_right _ _)
  let q := d / Gs
  have hq : 0 < q := div_pos hd hGs
  let I := Icc (s : ℝ) (t : ℝ)
  let k := Real.sqrt (2 * q)
  let F := fun x => Real.sqrt (Y x + q) - (k / 2) * flowTime L x
  have hF (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt F (derivWithin F (Ici 0) x) I x ∧ derivWithin F (Ici 0) x ≤ 0 := by
    have hx₀ := s.coe_nonneg.trans hx.1
    let b : ℝ≥0 := ⟨x, hx₀⟩
    have hb : b ∈ Icc s t := hx
    have hbx : (b : ℝ) = x := rfl
    have hsub : ENNReal.ofReal x < criticalIntensity L := by
      rw [← hbx, ENNReal.ofReal_coe_nnreal]
      exact sub hb.2
    have hc : 0 < chiReal L x := chiReal_pos hsub
    have hT : HasDerivWithinAt (flowTime L) (flowG L x * chiReal L x) (Ici 0) x :=
      ((chiD b hb.2).log hc.ne').congr_deriv (by rw [hbx]; field_simp)
    have hYd : HasDerivWithinAt Y (derivWithin Y (Ici 0) x) (Ici 0) x :=
      (hstep b hb).2.1.hasDerivWithinAt
    have hf := ((hYd.add_const q).sqrt (add_pos_of_nonneg_of_pos (hY₀ x) hq).ne').sub
      (hT.const_mul (k / 2))
    change HasDerivWithinAt F _ (Ici 0) x at hf
    rw [hf.derivWithin (uniqueDiffOn_Ici 0 x hx₀)]
    refine ⟨hf.mono (fun y hy => s.coe_nonneg.trans hy.1), sub_nonpos.mpr ?_⟩
    have hspeed : 0 < flowG L x * chiReal L x :=
      mul_pos (hG b hb.2) hc
    have hdy := (hstep b hb).2.2.1.trans (hstep b hb).2.2.2
    change timeDeriv L Y (b : ℝ) ≤ Real.sqrt ((eta1 L b).toReal * Y b / Gs) at hdy
    rw [hbx, timeDeriv_eq _ hx₀ hsub] at hdy
    have hε : Real.sqrt ((eta1 L b).toReal * Y x / Gs) ≤ k * Real.sqrt (Y x + q) := by
      dsimp only [k]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * q)]
      apply Real.sqrt_le_sqrt
      calc _ ≤ 2 * d * Y x / Gs :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (eta_real b hb) (hY₀ x)) hGs.le
           _ = 2 * q * Y x := by ring
           _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hq.le
    apply (div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hY₀ x) hq)))).mpr
    calc
      _ ≤ (k * Real.sqrt (Y x + q)) * (flowG L x * chiReal L x) :=
        (div_le_iff₀ hspeed).mp (hdy.trans hε)
      _ = _ := by ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (s : ℝ) t)
    (fun x hx => (hF x hx).1.continuousWithinAt)
    (fun x hx => (hF x (interior_subset hx)).1.mono interior_subset)
    (fun x hx => (hF x (interior_subset hx)).2)
  have hroot : Real.sqrt (Y t + q) ≤ Real.sqrt (Y s + q) + k / 2 * h := by
    have hs' : (s : ℝ) ≤ t := by exact_mod_cast hst.le
    have hz := hanti ⟨le_rfl, hs'⟩ ⟨hs', le_rfl⟩ hs'
    dsimp only [F, h] at *
    linarith
  have hk : k ^ 2 = 2 * q := Real.sq_sqrt (by positivity)
  have hYt : Y t ≤ 2 * Y s + q * (1 + h ^ 2) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt (add_nonneg (hY₀ t) hq.le)] at hsq
    nlinarith only [hsq, hk, Real.sq_sqrt (add_nonneg (hY₀ s) hq.le),
      sq_nonneg (Real.sqrt (Y s + q) - k / 2 * h),
      congrArg (fun v : ℝ => v * h ^ 2) hk]
  have hU : 0 ≤ d / flowG L t := div_nonneg hd.le hGt.le
  have hdu : d ≤ d / flowG L t := (le_div_iff₀ hGt).mpr (by nlinarith only [hGt₁, hd])
  have hqu : q ≤ 2 * (d / flowG L t) := by
    dsimp [q]
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ hGs hGt).mpr (by nlinarith only [hratio, hd])
  apply (exceptional_le ht (fun A => (excess_bounds hL₁ hs hGs A).2) (inv_nonneg.mpr hGs.le)).trans
  apply ENNReal.ofReal_le_ofReal
  have het : volumeBiasedReal L t (finLift fun A => max (attachRate L s 1 A - 3 / 2) 0) = Y t := by
    simp only [Y, D, f, Real.toNNReal_coe]
  rw [het]
  calc
    2 * Y t ≤ 8 * d + 2 * q * (1 + h ^ 2) := by linarith [hYs.trans (eta_real s ⟨le_rfl, hst.le⟩)]
    _ ≤ 8 * (d / flowG L t) + 4 * (d / flowG L t) * (1 + h ^ 2) := by
      nlinarith only [hdu, mul_le_mul_of_nonneg_right hqu (show 0 ≤ 1 + h ^ 2 by positivity)]
    _ ≤ _ := by
      rw [mul_div_assoc]
      nlinarith only [hU, mul_nonneg hU hh, mul_nonneg hU (sq_nonneg h)]

end Z6
