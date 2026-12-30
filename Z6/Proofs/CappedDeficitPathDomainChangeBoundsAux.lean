module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ExteriorDeficitDomainOrderOnLattice
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns
import all Z6.Proofs.LabelledLatticeIntegrability
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux

/-!
# Domain changes at fixed contacts

Positivity of the difference of exterior label measures controls all unit phases by the scalar
case.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1299

abbrev Pt := Fin 6 → ℤ
abbrev Block := Finset Pt
variable {L : ℕ} {β : ℝ≥0}

private theorem contact_eq (L : ℕ) (F : Block) (b c : Pt) (q : Pt → Pt → ℝ)
    (hq : ∀ x y, 0 ≤ q x y) :
    ENNReal.ofReal (F18.contactSum L F b c q) =
      ∑' x : {x : Pt // x ∉ F}, ∑' y : {y : Pt // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ENNReal.ofReal (q x y) := by
  let f (x y : {x : Pt // x ∉ F}) := interaction L (x.val - b) * interaction L (y.val - c) * q x y
  have hJ (x y : {x : Pt // x ∉ F}) :
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) :=
    mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
  have hn (x y) : 0 ≤ f x y := mul_nonneg (hJ x y) (hq x y)
  have hx : Summable fun x => ∑' y, f x y :=
    Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L b) _ fun x hx h =>
      hx (by simp [f, h])
  have hy (x) : Summable (f x) :=
    Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L c) _ fun y hy h =>
      hy (by simp [f, h])
  change ENNReal.ofReal (∑' x, ∑' y, f x y) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hn x)) hx]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (hn x) (hy x)]
  exact tsum_congr fun y => ENNReal.ofReal_mul (hJ x y)

private theorem labels_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F V : Block} (h : F ⊆ V) (b c : Pt) :
    F18.exteriorLabels L β V b c ≤ F18.exteriorLabels L β F b c := by
  refine Measure.le_iff.mpr fun s hs => ?_
  simp only [F18.exteriorLabels, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  refine tsum_le_tsum fun p => mul_le_mul_left ?_ _
  rw [contact_eq _ _ _ _ _ (fun x y => Auxiliary47.vertexDeficit_nonneg L β V x _ y _),
    contact_eq _ _ _ _ _ (fun x y => Auxiliary47.vertexDeficit_nonneg L β F x _ y _)]
  exact Auxiliary730.contact_anti h b c
    (fun x y => ENNReal.ofReal (vertexDeficit L β F x p.1 y p.2))
    (fun x y => ENNReal.ofReal (vertexDeficit L β V x p.1 y p.2))
    (fun x y => ENNReal.ofReal_le_ofReal
      ((exterior_deficit_domain_order_on_lattice L β hβ F V h).2 x _ y _))

theorem phase_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F B : Block) (b c : Pt) (k : EuclideanSpace ℝ (Fin 6)) :
    ‖clockLabelledG L β F b c (F16.latticePhase k) -
        clockLabelledG L β (F ∪ B) b c (F16.latticePhase k)‖ₑ ≤
      ENNReal.ofReal |clockDeficit L β F 1 1 b c - clockDeficit L β (F ∪ B) 1 1 b c| := by
  let μ := F18.exteriorLabels L β F b c
  let ν := F18.exteriorLabels L β (F ∪ B) b c
  let f (p : Pt × Pt) := F16.latticePhase k (p.2 - p.1)
  have h : ν ≤ μ := labels_le hβ Finset.subset_union_left b c
  have : IsFiniteMeasure μ := ⟨by
    unfold μ; rw [Auxiliary883.exteriorLabels_mass hβ]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ h
  have hn (p) : ‖f p‖ = 1 := by simp [f, F16.latticePhase]
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).mono'
    (measurable_of_countable f).aestronglyMeasurable (ae_of_all _ fun p => (hn p).le)
  have he : (∫ p, f p ∂μ) - (∫ p, f p ∂ν) = ∫ p, f p ∂(μ - ν) := by
    rw [sub_eq_iff_eq_add, ← integral_add_measure (hi.mono_measure Measure.sub_le)
      (hi.mono_measure h), Measure.sub_add_cancel_of_le h]
  change ‖(∫ p, f p ∂μ) - (∫ p, f p ∂ν)‖ₑ ≤ _
  rw [he]
  refine (eNorm_integral_le_lintegral_eNorm f).trans ?_
  simp only [← ofReal_norm, hn, ENNReal.ofReal_one, lintegral_const, one_mul]
  rw [Measure.sub_apply MeasurableSet.univ h]
  unfold μ ν
  rw [Auxiliary883.exteriorLabels_mass hβ, Auxiliary883.exteriorLabels_mass hβ,
    ← ENNReal.ofReal_sub _ (Auxiliary635.clockDeficit_nonneg hβ _ _ _)]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem off_zero (L : ℕ) (β : ℝ≥0) (F : Block) (m : ℕ+) (x y : Pt)
    (h : x ∈ F ∨ y ∈ F) : offDeficit L β F 1 m x y = 0 := by
  have hm : (m : ℕ) ≠ 0 := m.ne_zero
  unfold offDeficit
  rcases h with h | h
  · simp [offMoment_of_mem L β h one_ne_zero, clusterOff_of_mem h]
  · simp [offMoment_of_mem L β h hm, clusterOff_of_mem h, hm]

private theorem all_sites (F : Block) (f : Pt → ℝ≥0∞) (h : ∀ x ∈ F, f x = 0) :
    ∑' x : {x : Pt // x ∉ F}, f x = ∑' x, f x :=
  tsum_subtype_eq_of_support_subset (s := {x | x ∉ F}) fun x hx he => hx (h x he)

private theorem clock_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Block) (m : ℕ+) (b c : Pt) :
    ENNReal.ofReal (clockDeficit L β F 1 m b c) =
      ∑' x : Pt, ∑' y : Pt, ENNReal.ofReal (interaction L (x - b)) *
        ENNReal.ofReal (interaction L (y - c)) * ENNReal.ofReal (offDeficit L β F 1 m x y) := by
  let f (x y : Pt) := ENNReal.ofReal (interaction L (x - b)) *
    ENNReal.ofReal (interaction L (y - c)) * ENNReal.ofReal (offDeficit L β F 1 m x y)
  have hz (x y : Pt) (h : x ∈ F ∨ y ∈ F) : f x y = 0 := by
    simp [f, off_zero L β F m x y h]
  rw [clockDeficit, PNat.val_ofNat, contact_eq _ _ _ _ _ (Auxiliary47.offDeficit_nonneg hβ F 1 m le_rfl m.pos)]
  simp only [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
  refine Eq.trans ?_ (all_sites F (fun x => ∑' y, f x y) fun x hx =>
    by simp [fun y => hz x y (.inl hx)])
  exact tsum_congr fun x => all_sites F (f x) fun y hy => hz x y (.inr hy)

private theorem clock_diff (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F B : Block) (m : ℕ+) (b c : Pt) :
    ENNReal.ofReal |clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B) 1 m b c| =
      ∑' x : Pt, ∑' y : Pt, ENNReal.ofReal (interaction L (x - b)) *
        ENNReal.ofReal (interaction L (y - c)) *
          ENNReal.ofReal (offDeficit L β F 1 m x y - offDeficit L β (F ∪ B) 1 m x y) := by
  have hq := (exterior_deficit_domain_order_on_lattice L β hβ F (F ∪ B)
    Finset.subset_union_left).1 1 m
  simp only [PNat.val_ofNat] at hq
  have hn (U : Block) : 0 ≤ clockDeficit L β U 1 m b c := by
    refine tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
      (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (Auxiliary47.offDeficit_nonneg hβ U 1 m le_rfl m.pos _ _)
  have hc : clockDeficit L β (F ∪ B) 1 m b c ≤ clockDeficit L β F 1 m b c := by
    rw [← ENNReal.ofReal_le_ofReal_iff (hn F), clock_eq hβ, clock_eq hβ]
    exact tsum_le_tsum fun x => tsum_le_tsum fun y =>
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (hq x y)) _
  rw [abs_of_nonneg (sub_nonneg.mpr hc)]
  apply (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := clockDeficit L β (F ∪ B) 1 m b c))).mp
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hc) (hn _), sub_add_cancel, clock_eq hβ, clock_eq hβ,
    ← tsum_add]
  refine tsum_congr fun x => ?_
  rw [← tsum_add]
  refine tsum_congr fun y => ?_
  rw [← mul_add, ← ENNReal.ofReal_add (sub_nonneg.mpr (hq x y))
    (Auxiliary47.offDeficit_nonneg hβ _ 1 m le_rfl m.pos x y), sub_add_cancel]

private theorem sum_diff (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F B : Block) (m : ℕ+) :
    (∑ b ∈ F, ∑ c ∈ F,
      ENNReal.ofReal |clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B) 1 m b c|) =
      ∑' x : Pt, ∑' y : Pt, ENNReal.ofReal (attachWeight L F x) *
        ENNReal.ofReal (attachWeight L F y) *
          ENNReal.ofReal (offDeficit L β F 1 m x y - offDeficit L β (F ∪ B) 1 m x y) := by
  have swap (f : Pt → Pt → ℝ≥0∞) :
      (∑ a ∈ F, ∑' x, f a x) = ∑' x, ∑ a ∈ F, f a x :=
    (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
  simp only [clock_diff hβ, swap]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Integrate an observable on the second cluster against the merger rate. -/
noncomputable def row (L : ℕ) (β : ℝ≥0) (F : Block) (f : Block → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' B : clustersOff F ω, mergeRate L F B * finLift f B ∂percolationMeasure L β

private theorem row_meas (L : ℕ) (F : Block) (f : Block → ℝ≥0∞) :
    Measurable fun ω => ∑' B : clustersOff F ω, mergeRate L F B * finLift f B :=
  Auxiliary45.measurable_tsum_clustersOff F (fun B => mergeRate L F B * finLift f B)
    (fun B hB => by simp [finLift, hB])

private theorem row_sum (L : ℕ) (β : ℝ≥0) (F : Block) (f : Pt → Block → ℝ≥0∞) :
    (∑ b ∈ F, row L β F (f b)) = row L β F (fun B => ∑ b ∈ F, f b B) := by
  unfold row
  rw [← lintegral_finsetSum F (fun b _ => row_meas L F (f b))]
  refine lintegral_congr fun ω => ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun B => ?_
  simp only [← Finset.mul_sum, finLift]
  split <;> simp

theorem row_add (L : ℕ) (β : ℝ≥0) (F : Block) (f g : Block → ℝ≥0∞) :
    row L β F f + row L β F g = row L β F (fun B => f B + g B) := by
  unfold row
  rw [← lintegral_add_left (row_meas L F f)]
  refine lintegral_congr fun ω => ?_
  rw [← tsum_add]
  refine tsum_congr fun B => ?_
  simp only [← mul_add, finLift]
  split <;> simp

private theorem row_sites (L : ℕ) (β : ℝ≥0) (F : Block) (f : Block → ℝ≥0∞)
    (hf : f ∅ = 0) :
    row L β F f = ∑' w, ENNReal.ofReal (attachWeight L F w) *
      ∫⁻ ω, finLift f (clusterOff F ω w) ∂percolationMeasure L β := by
  have hm (w : Pt) : Measurable fun ω => finLift f (clusterOff F ω w) :=
    (Auxiliary52.meas_finLift f).comp (Auxiliary47.measurable_clusterOff' F w)
  simp_rw [← lintegral_const_mul _ (hm _)]
  have hm2 (w : Pt) : Measurable fun ω => ENNReal.ofReal (attachWeight L F w) *
      finLift f (clusterOff F ω w) := measurable_const.mul (hm w)
  rw [← lintegral_tsum (fun w => (hm2 w).aemeasurable)]
  refine lintegral_congr fun ω => ?_
  simp only [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
  rw [Auxiliary49.tsum_clustersOff_vertices F ω
    (fun B w => ENNReal.ofReal (attachWeight L F w) * finLift f B)]
  refine Eq.trans ?_ (all_sites F (fun w =>
    ENNReal.ofReal (attachWeight L F w) * finLift f (clusterOff F ω w)) ?_)
  · exact tsum_congr fun w => by rw [clusterOff_of_notMem w.2]
  · intro x hx
    simp [clusterOff_of_mem hx, finLift, hf]

/-- The specialization of the three weighted sums to seed attachment weights. -/
noncomputable def triple (L : ℕ) (β : ℝ≥0) (F : Block) (q : Block → Pt → Pt → ℝ) :=
  ∑' x, ∑' y, ∑' w, ENNReal.ofReal (attachWeight L F x) * ENNReal.ofReal (attachWeight L F y) *
    ENNReal.ofReal (attachWeight L F w) *
    ∫⁻ ω, finLift (fun B => ENNReal.ofReal (q B x y)) (clusterOff F ω w) ∂percolationMeasure L β

private theorem triple_eq (L : ℕ) (β : ℝ≥0) (F : Block) (q : Block → Pt → Pt → ℝ)
    (hq : ∀ x y, q ∅ x y = 0) :
    triple L β F q = row L β F (fun B => ∑' x, ∑' y,
      ENNReal.ofReal (attachWeight L F x) * ENNReal.ofReal (attachWeight L F y) *
      ENNReal.ofReal (q B x y)) := by
  rw [row_sites _ _ _ _ (by simp [hq])]
  let J (x : Pt) := ENNReal.ofReal (attachWeight L F x)
  let g (w x y : Pt) (ω : Bond → Bool) :=
    finLift (fun B => ENNReal.ofReal (q B x y)) (clusterOff F ω w)
  have hm (w x y) : Measurable (g w x y) :=
    (Auxiliary52.meas_finLift _).comp (Auxiliary47.measurable_clusterOff' _ _)
  have hm' (w x y) : Measurable fun ω => J x * J y * g w x y ω :=
    measurable_const.mul (hm w x y)
  have hs (w x) : Measurable fun ω => ∑' y, J x * J y * g w x y ω :=
    Measurable.tsum (hm' w x)
  change (∑' x, ∑' y, ∑' w, J x * J y * J w * ∫⁻ ω, g w x y ω ∂percolationMeasure L β) = _
  simp_rw [show ∀ x, (∑' y, ∑' w, J x * J y * J w *
    ∫⁻ ω, g w x y ω ∂percolationMeasure L β) =
      ∑' w, ∑' y, J x * J y * J w * ∫⁻ ω, g w x y ω ∂percolationMeasure L β from
    fun x => tsum_comm]
  rw [tsum_comm]
  refine tsum_congr fun w => ?_
  have he (ω) : finLift (fun B => ∑' x, ∑' y, J x * J y * ENNReal.ofReal (q B x y))
      (clusterOff F ω w) = ∑' x, ∑' y, J x * J y * g w x y ω := by
    unfold g finLift
    split <;> simp
  change _ = J w * ∫⁻ ω, finLift (fun B => ∑' x, ∑' y, J x * J y * ENNReal.ofReal (q B x y))
    (clusterOff F ω w) ∂percolationMeasure L β
  simp_rw [he, lintegral_tsum (fun x => (hs w x).aemeasurable),
    lintegral_tsum (fun y => (hm' w _ y).aemeasurable), lintegral_const_mul _ (hm w _ _),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => tsum_congr fun y => by ac_rfl

noncomputable def incSum (L : ℕ) (β : ℝ≥0) (F B : Block) (m : ℕ+) :=
  ∑' x, ENNReal.ofReal (attachWeight L F x) *
    ENNReal.ofReal (momentDeletionIncrement L β F B m x)

private theorem hit_sum (L : ℕ) (F B : Block) (p : ℕ+) :
    (∑' x, ENNReal.ofReal (attachWeight L F x) *
      ENNReal.ofReal (if x ∈ B then (B.card : ℝ) ^ (p : ℕ) else 0)) =
      mergeRate L F B * (B.card : ℝ≥0∞) ^ (p : ℕ) := by
  rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
  refine Eq.trans (tsum_subtype_eq_of_support_subset (s := (B : Set Pt))
    (f := fun x => ENNReal.ofReal (attachWeight L F x) *
      ENNReal.ofReal (if x ∈ B then (B.card : ℝ) ^ (p : ℕ) else 0)) ?_).symm ?_
  · intro x hx
    by_contra h
    exact hx (by simp [show x ∉ B from h])
  · refine tsum_congr fun x => ?_
    simp [ENNReal.ofReal_pow]

private theorem hit_inc (L : ℕ) (β : ℝ≥0) (F B : Block) (p m : ℕ+) :
    (∑' x, ∑' y, ENNReal.ofReal (attachWeight L F x) *
      ENNReal.ofReal (attachWeight L F y) * ENNReal.ofReal
        ((if x ∈ B then (B.card : ℝ) ^ (p : ℕ) else 0) * momentDeletionIncrement L β F B m y)) =
    mergeRate L F B * (B.card : ℝ≥0∞) ^ (p : ℕ) * incSum L β F B m := by
  rw [← hit_sum, incSum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [ENNReal.ofReal_mul (by split <;> positivity)]
  ac_rfl

theorem sum_scalar_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Block) (m : ℕ+)
    (hid : triple L β F (fun B x y =>
      offDeficit L β F 1 m x y - offDeficit L β (F ∪ B) 1 m x y) ≤
      triple L β F (fun B x y =>
        (if x ∈ B then (B.card : ℝ) ^ (1 : ℕ) else 0) * momentDeletionIncrement L β F B m y) +
      triple L β F (fun B x y =>
        (if y ∈ B then (B.card : ℝ) ^ (m : ℕ) else 0) * momentDeletionIncrement L β F B 1 x)) :
    (∑ b ∈ F, ∑ c ∈ F, row L β F fun B =>
      ENNReal.ofReal |clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B) 1 m b c|) ≤
      row L β F (fun B => mergeRate L F B * B.card * incSum L β F B m +
        mergeRate L F B * (B.card : ℝ≥0∞) ^ (m : ℕ) * incSum L β F B 1) := by
  simp_rw [row_sum, sum_diff hβ]
  rw [triple_eq _ _ _ _ (by simp), triple_eq _ _ _ _ (by simp),
    triple_eq _ _ _ _ (by simp), row_add] at hid
  refine hid.trans_eq (congrArg (row L β F) (funext fun B => ?_))
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa using hit_inc L β F B 1 m
  · rw [tsum_comm]
    refine Eq.trans ?_ (hit_inc L β F B m 1)
    exact tsum_congr fun y => tsum_congr fun x => by rw [mul_comm (ENNReal.ofReal (attachWeight L F x))]

theorem inc_eq (hg : 0 < flowG L β * chiReal L β) (hz : 0 < zetaReal L β)
    {F : Block} (hF : F.Nonempty) (B : Block) (m : ℕ+)
    (hn : ∀ x, offMoment L β (F ∪ B) m x ≤ offMoment L β F m x ∧ offMoment L β F m x < ⊤)
    (hs : Summable (fun x => attachWeight L F x * momentDeletionIncrement L β F B m x)) :
    incSum L β F B m = ENNReal.ofReal (flowG L β * chiReal L β) *
      ENNReal.ofReal (zetaReal L β) ^ ((m : ℕ) - 1) * F.card *
      ENNReal.ofReal (contactLoss L β m F B) := by
  have hd : 0 < flowG L β * chiReal L β * zetaReal L β ^ ((m : ℕ) - 1) * F.card :=
    mul_pos (mul_pos hg (pow_pos hz _)) (by exact_mod_cast Finset.card_pos.mpr hF)
  have he : incSum L β F B m = ENNReal.ofReal (contactLossNum L β m F B) := by
    unfold contactLossNum incSum
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (attachWeight_nonneg L F x)
      (sub_nonneg.mpr (ENNReal.toReal_mono (hn x).2.ne (hn x).1))) hs]
    exact tsum_congr fun x => (ENNReal.ofReal_mul (attachWeight_nonneg L F x)).symm
  rw [he, contactLoss, ← ENNReal.ofReal_pow hz.le, ← ENNReal.ofReal_mul hg.le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (mul_pos hg (pow_pos hz _)).le,
    ← ENNReal.ofReal_mul hd.le, mul_div_cancel₀ _ hd.ne']

theorem row_mono (L : ℕ) (β : ℝ≥0) (F : Block) {r d : ℝ≥0∞} {f g : Block → ℝ≥0∞}
    (h : ∀ B, Disjoint F B → r * f B ≤ d * g B) :
    r * row L β F f ≤ d * row L β F g := by
  unfold row
  rw [← lintegral_const_mul _ (row_meas L F f), ← lintegral_const_mul _ (row_meas L F g)]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun B => ?_
  rw [mul_left_comm r, mul_left_comm d]
  apply mul_le_mul_right
  by_cases hb : B.val.Finite
  · simp only [finLift, dite_eq_left hb]
    apply h
    refine Finset.disjoint_left.mpr fun x hx hxB => ?_
    have hx' := hb.mem_toFinset.mp hxB
    rcases B with ⟨_, y, hy, rfl⟩
    exact Auxiliary49.not_mem_of_mem_cluster_closeAt hy hx' hx
  · simp [finLift, hb]

theorem row_le (L : ℕ) (β : ℝ≥0) (F : Block) {f g : Block → ℝ≥0∞} (h : ∀ B, f B ≤ g B) :
    row L β F f ≤ row L β F g := by
  simpa only [one_mul] using row_mono L β F (r := 1) (d := 1) (f := f) (g := g)
    (fun B _ => by simpa only [one_mul] using h B)

private theorem pair_lower (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Pt → Set Pt → ℝ≥0∞) :
    (∫⁻ ω, finLift (fun F => row L β F (fun B => B.card * f F B)) (cluster ω 0)
      ∂percolationMeasure L β) ≤
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Pt // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) := by
  let Φ (B A : Set Pt) := mergeRate L A B * finLift (fun D => D.card * f A D) B
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ f,
    lintegral_comp_cluster_eq_tsum hβ (finLift (fun F => row L β F (fun B => B.card * f F B)))]
  refine le_trans (b := ∫⁻ ω, ∑' B : {B : Set Pt // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    Φ B (cluster ω 0) ∂percolationMeasure L β) ?_ ?_
  · rw [Auxiliary227.lintegral_pairs_eq_tsum hβ Φ (fun _ _ h => by simp [Φ, finLift, h])]
    simp only [finLift_coe]
    exact le_rfl
  · refine lintegral_mono fun ω => tsum_le_tsum fun B => ?_
    by_cases h : B.val.Finite
    · simp only [Φ, finLift, dite_eq_left h, h.coe_toFinset, h.encard_eq_coe_toFinset_card,
        ENat.toENNReal_coe]
      exact le_of_eq (by ac_rfl)
    · simp [Φ, finLift, h]

/-- Remove the cap pointwise on the root cluster, then expose the exterior. -/
theorem cap_pair (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (α : ℝ)
    (a : ℝ) (d : ℝ≥0∞) (t : Block → Pt → Pt → ℝ≥0∞) (f : Set Pt → Set Pt → ℝ≥0∞)
    (hc : ∀ (ω : Bond → Bool) (b c : Pt), c ∈ cluster ω b →
      (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β →
      switchingFactor L β ^ (n - 1) * ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤ a)
    (ht : ∀ F : Block, F.Nonempty →
      (∑ b ∈ F, ∑ c ∈ F, t F b c) ≤ d * F.card * row L β F (fun B => B.card * f F B)) :
    rootBracket L β (fun ω => finLift fun F =>
      ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
        ∑ b ∈ F, ∑ c ∈ F,
          if (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β then
            ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * t F b c else 0) ≤
    ENNReal.ofReal a * d * rootBracket L β (fun ω A =>
      ∑' B : {B : Set Pt // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) := by
  refine le_trans ?_ (mul_le_mul_right (pair_lower hβ f) _)
  let H (F : Block) := row L β F (fun B => B.card * f F B)
  have hm : Measurable fun ω => finLift H (cluster ω 0) :=
    (Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster 0)
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  obtain ⟨F, hF⟩ := (hω 0).exists_finset_coe
  have hne : F.Nonempty := ⟨0, show (0 : Pt) ∈ (F : Set Pt) from
    hF.symm ▸ mem_cluster_self ω 0⟩
  have h0 : (F.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
  rw [← hF, finLift_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.div_le_iff h0 (by finiteness)]
  refine le_trans ?_ ((mul_le_mul_right (ht F hne) (ENNReal.ofReal a)).trans_eq
    (show ENNReal.ofReal a * (d * F.card * H F) = _ from by ac_rfl))
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc' => ?_
  split
  · rename_i hcap
    have hbc : c ∈ cluster ω b := by
      rw [cluster_eq_of_mem (show b ∈ cluster ω 0 from hF ▸ hb), ← hF]
      exact hc'
    have hw := ENNReal.ofReal_le_ofReal (hc ω b c hbc hcap)
    rw [ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at hw
    rw [← mul_assoc]
    exact mul_le_mul_left hw _
  · simp

end Z6.Auxiliary1299
