module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
public import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux3
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Foundations.SmallFrequency
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Defs.Sec10
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Spatial.PivotalPathSwitchingAux

/-! # Common-cluster bounds and weighted two-contact transport -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary541

abbrev Pt := Fin 6 → ℤ
abbrev Ω := Bond → Bool
abbrev Vec := EuclideanSpace ℝ (Fin 6)
variable {L : ℕ} {β : ℝ≥0}

open Auxiliary538

/-! ### Expansion at the two contact labels and conditioning on the first cluster -/

noncomputable def exterior (L : ℕ) (F : Finset Pt) (b c : Pt)
    (w : Set Pt → ℝ≥0∞) (ω : Ω) :=
  ∑' A : clustersOff F ω, w A * jmass L A b * jmass L A c

noncomputable def Hm (L : ℕ) (β : ℝ≥0) (m : ℕ) (F : Finset Pt) (b c : Pt) :=
  ∫⁻ ω, exterior L F b c (fun A => (A.encard : ℝ≥0∞) ^ m) ω ∂percolationMeasure L β

open Auxiliary558

noncomputable def common (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (m : ℕ) (u v : Pt) :=
  ∫⁻ ω in {ω | v ∈ clusterOff F ω u}, ((clusterOff F ω u).encard : ℝ≥0∞) ^ m
    ∂percolationMeasure L β

noncomputable def D (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (p m : ℕ+) (u v : Pt) (ω : Ω) :=
  finLift (fun B => (B.card : ℝ≥0∞) ^ (p : ℕ) *
    (offMoment L β F m v - offMoment L β (F ∪ B) m v)) (clusterOff F ω u)

private theorem D_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Pt) (p m : ℕ+) (u v : Pt) (hu : u ∉ F) (hv : v ∉ F)
    (hq : offDeficit L β F p m u v ≤ (common L β F ((p : ℕ) + (m : ℕ)) u v).toReal) :
    (∫⁻ ω, D L β F p m u v ω ∂percolationMeasure L β) ≤ common L β F ((p : ℕ) + (m : ℕ)) u v := by
  let S := {ω : Ω | clusterOff F ω u ≠ clusterOff F ω v}
  let T := fun ω : Ω => ((clusterOff F ω u).encard : ℝ≥0∞) ^ (p : ℕ) *
    ((clusterOff F ω v).encard : ℝ≥0∞) ^ (m : ℕ)
  have hc : Cond L β u := fun B _ h => cluster_conditioning_indep L β B u h
  have h : (∫⁻ ω, D L β F p m u v ω ∂percolationMeasure L β) +
      (∫⁻ ω in S, T ω ∂percolationMeasure L β) = offMoment L β F p u * offMoment L β F m v := by
    rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct F u v)]
    conv_rhs => lhs; unfold offMoment
    rw [lintegral_exterior_partition hβ F ⟨u, hu⟩, lintegral_exterior_partition hβ F ⟨u, hu⟩,
      lintegral_exterior_partition hβ F ⟨u, hu⟩, ← tsum_add, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun B => ?_
    have hE := measurable_clusterEvent F u B.val
    have ht : ∀ ω ∈ clusterEvent F u B.val, S.indicator T ω =
        (B.val.card : ℝ≥0∞) ^ (p : ℕ) *
          ((clusterOff (F ∪ B.val) ω v).encard : ℝ≥0∞) ^ (m : ℕ) := by
      intro ω hω
      have hu' := pt_u hu hω
      by_cases hb : v ∈ B.val
      · have hs : ω ∉ S := by simp [S, hu', pt_in hω B.property hb]
        rw [indicator_of_notMem hs, pt_in_W ω hb]
        simp [m.ne_zero]
      have hs : ω ∈ S := by
        intro he
        have hv' : v ∈ clusterOff F ω v := by rw [clusterOff_of_notMem hv]; exact mem_cluster_self ..
        rw [← he, hu'] at hv'
        exact hb hv'
      rw [indicator_of_mem hs]
      simp only [T, hu', pt_out hω hb, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [setLIntegral_congr_fun hE ht, lintegral_const_mul' _ _ (by finiteness),
      moment_cond L β F u v B.val B.property hc m,
      setLIntegral_congr_fun hE (f := D L β F p m u v)
        (g := fun _ => (B.val.card : ℝ≥0∞) ^ (p : ℕ) *
          (offMoment L β F m v - offMoment L β (F ∪ B.val) m v))
        (fun ω hω => by rw [D, pt_u hu hω, finLift_coe]),
      setLIntegral_congr_fun hE (f := fun ω => ((clusterOff F ω u).encard : ℝ≥0∞) ^ (p : ℕ))
        (g := fun _ => (B.val.card : ℝ≥0∞) ^ (p : ℕ))
        (fun ω hω => by simp [pt_u hu hω]),
      setLIntegral_const, setLIntegral_const]
    have hh := tsub_add_cancel_of_le (offMoment_union_le L β F B.val m v)
    calc _ = (B.val.card : ℝ≥0∞) ^ (p : ℕ) * percolationMeasure L β (clusterEvent F u B.val) *
            ((offMoment L β F m v - offMoment L β (F ∪ B.val) m v) +
              offMoment L β (F ∪ B.val) m v) := by ring
         _ = _ := by rw [hh]
  have hfin := ENNReal.mul_ne_top (Auxiliary47.offMoment_lt_top hβ F p u).ne
    (Auxiliary47.offMoment_lt_top hβ F m v).ne
  rw [← h] at hfin
  obtain ⟨hi, ht⟩ := ENNReal.add_ne_top.mp hfin
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hi ht, ENNReal.toReal_mul, ← eq_sub_iff_add_eq] at hh
  rw [← ENNReal.ofReal_toReal hi, hh]
  exact ENNReal.ofReal_le_of_le_toReal hq

theorem exterior_eq (L : ℕ) (F : Finset Pt) (b c : Pt) (w : Set Pt → ℝ≥0∞) (ω : Ω) :
    exterior L F b c w ω = ∑' x : {x : Pt // x ∉ F}, ∑' y : {y : Pt // y ∉ F},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        {η : Ω | y.val ∈ clusterOff F η x}.indicator (fun η => w (clusterOff F η x)) ω := by
  unfold exterior
  simp only [jmass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  conv_lhs => arg 1; ext; rw [tsum_comm]
  rw [Auxiliary49.tsum_clustersOff_vertices F ω (fun A x => ∑' y : A, w A *
    ENNReal.ofReal (interaction L (b - x)) * ENNReal.ofReal (interaction L (c - y.val)))]
  refine tsum_congr fun x => ?_
  let A := cluster (closeAt F ω) x
  let f (y : Pt) := w A * ENNReal.ofReal (interaction L (b - x.val)) *
    ENNReal.ofReal (interaction L (c - y))
  rw [tsum_subtype A f]
  refine Eq.trans ?_ (tsum_subtype {y : Pt | y ∉ F} (fun y =>
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y - c)) *
    {η : Ω | y ∈ clusterOff F η x}.indicator (fun η => w (clusterOff F η x)) ω)).symm
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ A
  · have ho := Auxiliary49.not_mem_of_mem_cluster_closeAt x.property hy
    simp only [f, Set.indicator_apply, Set.mem_ofPred_eq, clusterOff_of_notMem x.property,
      show cluster (closeAt F ω) x = A from rfl, hy, ho, ite_true,
      ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
    rw [← Bridge.interaction_neg L (b - x.val), ← Bridge.interaction_neg L (c - y),
      neg_sub, neg_sub]; ac_rfl
  · simp [Set.indicator_apply, clusterOff_of_notMem x.property, A] at hy ⊢
    simp [hy]

private theorem measTerm (L : ℕ) (F : Finset Pt) (b c : Pt) (w : Set Pt → ℝ≥0∞)
    (hw : Measurable w) (x y : {x : Pt // x ∉ F}) :
    Measurable (fun ω => ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      {η : Ω | y.val ∈ clusterOff F η x}.indicator (fun η => w (clusterOff F η x)) ω) :=
  measurable_const.mul ((hw.comp (Auxiliary47.measurable_clusterOff' F x)).indicator
    ((Auxiliary47.measurable_clusterOff' F x) (measurableSet_mem y.val)))

theorem measExt (L : ℕ) (F : Finset Pt) (b c : Pt) (w : Set Pt → ℝ≥0∞) (hw : Measurable w) :
    Measurable (exterior L F b c w) := by
  simp_rw [funext (exterior_eq L F b c w)]
  exact Measurable.tsum fun x => Measurable.tsum (measTerm L F b c w hw x)

theorem Hm_eq (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (b c : Pt) (m : ℕ) :
    Hm L β m F b c = ∑' x : {x : Pt // x ∉ F}, ∑' y : {y : Pt // y ∉ F},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        common L β F m x y := by
  have h := measTerm L F b c _ (Bridge.measurable_coe_encard.pow_const m)
  unfold Hm
  simp_rw [exterior_eq]
  rw [lintegral_tsum fun x => (Measurable.tsum (h x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_tsum fun y => (h x y).aemeasurable]
  refine tsum_congr fun y => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator (show MeasurableSet {η : Ω | y.val ∈ clusterOff F η x} from (Auxiliary47.measurable_clusterOff' F x) (measurableSet_mem y.val))]
  rfl

/-! ### Uniform contact and Fourier residual bounds -/

private theorem vb_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : Set Pt → ℝ≥0∞}
    {a : ℝ≥0∞} (hf : ∀ A, f A ≤ a) : volumeBiased L β f ≤ a := by
  have h := volumeBiased_const_mul hβ a (fun _ => 1)
  simp only [mul_one, Auxiliary265.volumeBiased_one hβ] at h
  exact (Auxiliary214.volumeBiased_mono f _ hf).trans h.le

def Row (L : ℕ) (β : ℝ≥0) (R : ℝ) :=
  ∀ (A B : Finset Pt) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
    attachRate L β m A ≤ (flowG L β)⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧
    contactLoss L β m A B ≤ R / flowG L β

private theorem res (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β)
    {R : ℝ} (hr : Row L β R) {B F : Finset Pt} (hb : B.Nonempty) (hd : Disjoint B F)
    (m : ℕ) (hm : m = 1 ∨ m = 2) :
    |contactResidual L β m B F| ≤ (R + 2) / flowG L β := by
  obtain ⟨h₁,h₂,h₃⟩ := hr B F m hb hd hm
  have hu (A : Finset Pt) : 0 ≤ attachRate L β m A := by unfold attachRate; positivity
  have ha (A : Set Pt) : 0 ≤ finLift (attachRate L β m) A ∧
      finLift (attachRate L β m) A ≤ (flowG L β)⁻¹ := by
    unfold finLift
    split
    · rename_i h
      refine ⟨hu _, ?_⟩
      rcases h.toFinset.eq_empty_or_nonempty with he | he
      · rw [he]; simp [attachRate, hg.le]
      exact (hr _ ∅ m he (by simp) hm).1
    · exact ⟨le_rfl, by positivity⟩
  have h := vb_bound hβ (fun A => ENNReal.ofReal_le_ofReal (ha A).2)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  unfold contactResidual
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun A => (ha A).1), add_div, div_eq_mul_inv 2]
  have hn := ENNReal.toReal_nonneg (a := volumeBiased L β
    (fun A => ENNReal.ofReal (finLift (attachRate L β m) A)))
  exact abs_le.mpr ⟨by linarith [hu B], by linarith [inv_pos.mpr hg]⟩

noncomputable def angle (k : Vec) : UnitAddTorus (Fin 6) :=
  fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)

private theorem mark (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (k : Vec) (hk : ‖k‖ * corrLength L β ≤ 1) (B : Set Pt) :
    ‖markResidual L β (angle k) B‖ ≤ 3 / flowG L β := by
  let θ := angle k
  have hp : 1 / 2 ≤ phi L β θ := by
    have h : torusFreqNorm θ ≤ ‖k‖ := by
      have he : θ = F19.rescaledTorusFrequency 1 k := by
        funext i; simp [θ, angle, F19.rescaledTorusFrequency]
      rw [he]; exact Auxiliary855.torusFreqNorm_le k
    have ht : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    have hc : 0 ≤ corrLength L β := Real.sqrt_nonneg _
    have hq : torusFreqNorm θ ^ 2 * xiSqReal L β ≤ 1 := by
      rw [← corrLength_sq, ← mul_pow]
      exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_right h hc).trans hk)
    linarith [one_sub_phi_le hL hβ θ]
  have hm := Auxiliary265.norm_fourierMark_le θ
  have ht := Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ
  have hr : ‖markRayleigh L β θ‖ ≤ 2 / flowG L β := by
    unfold markRayleigh
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < phi L β θ by linarith),
      div_le_iff₀ (by linarith : 0 < phi L β θ)]
    refine le_trans (b := (flowG L β)⁻¹) ?_ ?_
    · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      refine (Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ _).trans (vb_bound hβ fun A => ?_)
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_mul (hm A) (ht A) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    · convert mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 / flowG L β by positivity) using 1
      ring
  unfold markResidual
  refine (norm_sub_le _ _).trans ((add_le_add (ht B) (d := 2 / flowG L β) ?_).trans ?_)
  · rw [norm_mul]
    exact (mul_le_mul hr (hm B) (norm_nonneg _) (by positivity)).trans (mul_one _).le
  · exact le_of_eq (by ring)

private theorem phase_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F B : Finset Pt)
    (v : Pt) (k : Vec) : ‖phasedDeletionIncrement L β F B v k‖ ≤
      momentDeletionIncrement L β F B 1 v := by
  have ht (A : Finset Pt) : ∑' y, twoPointOff L β A v y ≠ ⊤ := by
    rw [← Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
    exact (Auxiliary47.offMoment_lt_top hβ A 1 v).ne
  have he (A : Finset Pt) : (offMoment L β A 1 v).toReal =
      ∑' y, (twoPointOff L β A v y).toReal := by
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff, ENNReal.tsum_toReal_eq
      (ne_top_of_tsum_ne_top (ht A))]
  have hs := (ENNReal.summable_toReal (ht F)).sub (ENNReal.summable_toReal (ht (F ∪ B)))
  unfold phasedDeletionIncrement momentDeletionIncrement
  rw [PNat.val_ofNat, he, he, ← (ENNReal.summable_toReal (ht F)).tsum_sub (ENNReal.summable_toReal (ht (F ∪ B)))]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · refine hs.congr fun y => ?_
    rw [norm_mul, F16.latticePhase, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono
        (ne_top_of_tsum_ne_top (ht F) y) (twoPointOff_union_le L β F B v y)))]
  · exact le_of_eq (tsum_congr fun y => by
      rw [norm_mul, F16.latticePhase, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono
          (ne_top_of_tsum_ne_top (ht F) y) (twoPointOff_union_le L β F B v y)))])

noncomputable def diffMark (L : ℕ) (β : ℝ≥0) (F B : Finset Pt) (k : Vec) :=
  markResidual L β (angle (-k)) B -
    (∑' x : Pt, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B F x (-k)) /
      (flowG L β * chiReal L β * B.card : ℝ)

private theorem dm_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (k : Vec) (hk : ‖k‖ * corrLength L β ≤ 1)
    (F B : Finset Pt) (hb : B.Nonempty) : ‖diffMark L β F B k‖ ≤ 4 / flowG L β := by
  have hc := Auxiliary214.chiReal_pos' hβ
  have hB : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  have hs := Auxiliary415.sum_attachWeight hL B
  have hw := Auxiliary415.attachWeight_nonneg L B
  have ht := ENNReal.summable_toReal (hs ▸ (show (B.card : ℝ≥0∞) ≠ ⊤ by finiteness) :
    (∑' x, ENNReal.ofReal (attachWeight L B x)) ≠ ⊤)
  have hh := congrArg ENNReal.toReal hs
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hh
  simp only [ENNReal.toReal_ofReal (hw _), ENNReal.toReal_natCast] at ht hh
  have hp (x : Pt) : ‖(attachWeight L B x : ℂ) * phasedDeletionIncrement L β B F x (-k)‖ ≤
      attachWeight L B x * chiReal L β := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
    refine mul_le_mul_of_nonneg_left ((phase_le hβ B F x _).trans ?_) (hw x)
    unfold momentDeletionIncrement
    refine (sub_le_self _ ENNReal.toReal_nonneg).trans ?_
    rw [chiReal_coe]
    apply ENNReal.toReal_mono (susceptibility_lt_top hβ).ne
    by_cases hx : x ∈ B
    · simp [offMoment, clusterOff_of_mem hx]
    exact Auxiliary49.offMoment_one_le_susceptibility L β B x hx
  have hsum := (ht.mul_right (chiReal L β)).of_nonneg_of_le (fun _ => norm_nonneg _) hp
  unfold diffMark
  refine (norm_sub_le _ _).trans ?_
  rw [show 4 / flowG L β = 3 / flowG L β + 1 / flowG L β by ring]
  refine add_le_add (mark hL hβ hg _ (by rwa [norm_neg]) _) ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hp (ht.mul_right _)).trans ?_)
  rw [tsum_mul_right, hh]
  exact le_of_eq (by field_simp)

/-! ### Integration of the two orientations of the deletion error -/

def Order (L : ℕ) (β : ℝ≥0) :=
  ∀ (F : Finset Pt) (p m : ℕ+) (u v : Pt), offDeficit L β F p m u v ≤
    (common L β F ((p : ℕ) + (m : ℕ)) u v).toReal

noncomputable def mon (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (p m : ℕ+) (v : Pt) (B : Finset Pt) :=
  (B.card : ℝ) ^ (p : ℕ) * momentDeletionIncrement L β F B m v

private theorem mon_nn (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Pt)
    (p m : ℕ+) (v : Pt) (B : Finset Pt) : 0 ≤ mon L β F p m v B :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (ENNReal.toReal_mono
    (Auxiliary47.offMoment_lt_top hβ F m v).ne (offMoment_union_le L β F B m v)))

private theorem mon_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Pt)
    (p m : ℕ+) (v : Pt) (B : Finset Pt) :
    ENNReal.ofReal (mon L β F p m v B) = (B.card : ℝ≥0∞) ^ (p : ℕ) *
      (offMoment L β F m v - offMoment L β (F ∪ B) m v) := by
  rw [mon, momentDeletionIncrement, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ F m v).ne,
    ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ (F ∪ B) m v).ne]

private theorem common_symm (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (m : ℕ)
    {u v : Pt} (hu : u ∉ F) (hv : v ∉ F) :
    common L β F m v u = common L β F m u v := by
  unfold common
  simp only [clusterOff_of_notMem hu, clusterOff_of_notMem hv]
  have he : {ω : Ω | u ∈ cluster (closeAt F ω) v} = {ω : Ω | v ∈ cluster (closeAt F ω) u} :=
    Set.ext fun ω => mem_cluster_comm _ _ _
  rw [he]
  refine setLIntegral_congr_fun (show MeasurableSet {ω : Ω | v ∈ cluster (closeAt F ω) u}
    from (measurable_clusterOff F u) (measurableSet_mem v)) fun ω hω => ?_
  simp only [cluster_eq_of_mem (show v ∈ cluster (closeAt F ω) u from hω)]

noncomputable def avg (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (f : Finset Pt → ℝ) (u : Pt) :=
  ∫⁻ ω, ENNReal.ofReal (finLift f (clusterOff F ω u)) ∂percolationMeasure L β

private theorem avg_mon (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ho : Order L β)
    {F : Finset Pt} (p m : ℕ+) {u v : Pt} (hu : u ∉ F) (hv : v ∉ F) :
    avg L β F (mon L β F p m v) u ≤ common L β F ((p : ℕ) + (m : ℕ)) u v := by
  refine le_trans ?_ (D_le hβ F p m u v hu hv (ho F p m u v))
  refine lintegral_mono fun ω => ?_
  simp only [D, finLift]
  split
  · exact (mon_eq hβ F p m v _).le
  · simp

private theorem avg_mono {F : Finset Pt} {u : Pt} (hu : u ∉ F) {f g : Finset Pt → ℝ}
    (h : ∀ B, B.Nonempty → Disjoint B F → f B ≤ g B) :
    avg L β F f u ≤ avg L β F g u := by
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  rw [clusterOff_of_notMem hu, finLift, finLift]
  split
  · rename_i hf
    exact h _ ⟨u, hf.mem_toFinset.mpr (mem_cluster_self ..)⟩ (Finset.disjoint_left.mpr
      fun _ hy => Auxiliary49.not_mem_of_mem_cluster_closeAt hu (hf.mem_toFinset.mp hy))
  · exact le_rfl

private theorem avg_mul (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (u : Pt)
    {a : ℝ} (ha : 0 ≤ a) (f : Finset Pt → ℝ) :
    avg L β F (fun B => a * f B) u = ENNReal.ofReal a * avg L β F f u := by
  unfold avg
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  simp only [finLift]
  split <;> simp [ENNReal.ofReal_mul ha]

private theorem measAvg {F : Finset Pt} {u : Pt} (hu : u ∉ F) (f : Finset Pt → ℝ) :
    Measurable fun ω => ENNReal.ofReal (finLift f (clusterOff F ω u)) := by
  have h (A : Set Pt) : ENNReal.ofReal (finLift f A) = finLift (fun B => ENNReal.ofReal (f B)) A := by
    unfold finLift; split <;> simp
  simp only [h, clusterOff_of_notMem hu]
  exact Auxiliary270.measurable_finLift_exterior F u _

private theorem avg_sum (L : ℕ) (β : ℝ≥0) {F : Finset Pt} {u : Pt} (hu : u ∉ F)
    (f g : Finset Pt → ℝ) :
    avg L β F (fun B => f B + g B) u ≤ avg L β F f u + avg L β F g u := by
  unfold avg
  rw [← lintegral_add_left (measAvg hu f)]
  refine lintegral_mono fun ω => ?_
  simp only [finLift]
  split
  · exact ENNReal.ofReal_add_le ..
  · simp

private theorem sum_bound {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · simp [tsum_eq_zero_of_not_summable h]

private theorem errors (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (b c : Pt)
    (f g : Finset Pt → Pt → ℝ) (hf : ∀ B v, 0 ≤ f B v) (hg : ∀ B v, 0 ≤ g B v)
    (a t : ℝ≥0∞) (m : ℕ)
    (h : ∀ u v, u ∉ F → v ∉ F →
      avg L β F (fun B => f B v) u + avg L β F (fun B => g B u) v ≤
        a * (common L β F m u v + t * common L β F 2 u v)) :
    ENNReal.ofReal (F18.rootErrors L β F b c f g) ≤
      a * (Hm L β m F b c + t * Hm L β 2 F b c) := by
  have hn (u v : Pt) (ω : Ω) : 0 ≤ finLift (fun B => f B v) (clusterOff F ω u) +
      finLift (fun B => g B u) (clusterOff F ω v) := by
    unfold finLift
    split_ifs <;> exact add_nonneg (by first | exact hf .. | exact le_rfl)
      (by first | exact hg .. | exact le_rfl)
  have hw (u v : Pt) := mul_nonneg (Bridge.interaction_nonneg L (u - b))
    (Bridge.interaction_nonneg L (v - c))
  unfold F18.rootErrors F18.contactSum
  rw [Hm_eq, Hm_eq]
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine (sum_bound _ fun u => tsum_nonneg fun v => mul_nonneg (hw ..)
    (integral_nonneg (hn _ _))).trans (tsum_le_tsum fun u => ?_)
  refine (sum_bound _ fun v => mul_nonneg (hw ..) (integral_nonneg (hn _ _))).trans
    (tsum_le_tsum fun v => ?_)
  rw [ENNReal.ofReal_mul (hw ..)]
  refine le_trans (mul_le_mul_right (le_trans ?_ (h u v u.property v.property)) _) (le_of_eq (by ring))
  unfold avg
  rw [← lintegral_add_left (measAvg u.property _)]
  let H := fun ω => finLift (fun B => f B v) (clusterOff F ω u) +
    finLift (fun B => g B u) (clusterOff F ω v)
  by_cases hi : Integrable H (percolationMeasure L β)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hn _ _))]
    exact lintegral_mono fun ω => ENNReal.ofReal_add_le ..
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le

noncomputable def errK (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (b c : Pt) :=
  flowG L β * chiReal L β * F18.rootErrors L β F b c
    (fun B y => |(B.card : ℝ) * contactResidual L β 1 B F * momentDeletionIncrement L β F B 2 y|)
    (fun B x => |2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B F * momentDeletionIncrement L β F B 1 x| +
      |zetaReal L β * B.card * contactResidual L β 2 B F * momentDeletionIncrement L β F B 1 x|)

noncomputable def errH (L : ℕ) (β : ℝ≥0) (k : Vec) (F : Finset Pt) (b c : Pt) :=
  let f (l : Vec) (B : Finset Pt) (v : Pt) :=
    ‖(B.card : ℂ) * diffMark L β F B l * phasedDeletionIncrement L β F B v l‖
  flowG L β * chiReal L β * F18.rootErrors L β F b c (f k) (f (-k))

private theorem coeff {G χ a C : ℝ} (hg : 0 < G) (hc : 0 < χ) (ha : a ≤ C)
    {w : ℝ} {b : ℝ≥0∞} (h : ENNReal.ofReal w ≤ ENNReal.ofReal (a / G) * b) :
    ENNReal.ofReal (G * χ * w) ≤ ENNReal.ofReal (C * χ) * b := by
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show G * χ * (a / G) = a * χ by field_simp]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by gcongr)) _

theorem boundH (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (ho : Order L β) {C : ℝ} (hC : 8 ≤ C)
    (F : Finset Pt) (b c : Pt) (k : Vec) (hk : ‖k‖ * corrLength L β ≤ 1) :
    ENNReal.ofReal (errH L β k F b c) ≤ ENNReal.ofReal (C * chiReal L β) * Hm L β 2 F b c := by
  let f (l : Vec) (B : Finset Pt) (v : Pt) :=
    ‖(B.card : ℂ) * diffMark L β F B l * phasedDeletionIncrement L β F B v l‖
  have hs (l : Vec) (hl : ‖l‖ * corrLength L β ≤ 1) (u v : Pt) (hu : u ∉ F) (hv : v ∉ F) :
      avg L β F (fun B => f l B v) u ≤ ENNReal.ofReal (4 / flowG L β) * common L β F 2 u v := by
    refine le_trans ?_ (mul_le_mul_right (avg_mon hβ ho 1 1 hu hv) _)
    rw [← avg_mul L β F u (by positivity)]
    refine avg_mono hu fun B hb _ => ?_
    simp only [f, norm_mul, Complex.norm_natCast, mon, PNat.val_ofNat, pow_one]
    rw [mul_left_comm]
    have hh := dm_le hL hβ hg l hl F B hb
    calc _ ≤ 4 / flowG L β * B.card * momentDeletionIncrement L β F B 1 v := by
            rw [mul_comm _ (B.card : ℝ)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) (phase_le hβ F B v l)
              (norm_nonneg _) (by positivity)
         _ = _ := by ring
  apply coeff hg (Auxiliary214.chiReal_pos' hβ) hC
  have h := errors L β F b c (f k) (f (-k)) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (ENNReal.ofReal (8 / flowG L β)) 0 2
  simp only [zero_mul, add_zero] at h
  refine h fun u v hu hv => (add_le_add (hs k hk u v hu hv)
    (hs (-k) (by rwa [norm_neg]) v u hv hu)).trans ?_
  rw [common_symm L β F 2 hu hv, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (by rw [show 4 / flowG L β + 4 / flowG L β = 8 / flowG L β by ring])

theorem boundK (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hz : 0 < zetaReal L β) (ho : Order L β)
    {R C : ℝ} (hR : 0 < R) (hr : Row L β R) (hC : 3 * (R + 2) ≤ C)
    (F : Finset Pt) (b c : Pt) :
    ENNReal.ofReal (errK L β F b c) ≤ ENNReal.ofReal (C * chiReal L β) *
      (Hm L β 3 F b c + ENNReal.ofReal (zetaReal L β) * Hm L β 2 F b c) := by
  let d := (R + 2) / flowG L β
  let z := zetaReal L β
  have hd : 0 ≤ d := by unfold d; positivity
  have ht : 0 ≤ z := hz.le
  unfold errK
  apply coeff hg (Auxiliary214.chiReal_pos' hβ) hC
  refine errors _ _ _ _ _ _ _ (fun _ _ => abs_nonneg _) (fun _ _ => by positivity)
    _ _ _ fun u v hu hv => ?_
  have he (p m : ℕ+) (w : Pt) (B : Finset Pt) (hb : B.Nonempty) (hf : Disjoint B F)
      (i : ℕ) (hi : i = 1 ∨ i = 2) (a : ℝ) (ha : 0 ≤ a) :
      |a * (B.card : ℝ) ^ (p : ℕ) * contactResidual L β i B F * momentDeletionIncrement L β F B m w|
        ≤ a * d * mon L β F p m w B := by
    rw [show a * (B.card : ℝ) ^ (p : ℕ) * contactResidual L β i B F *
      momentDeletionIncrement L β F B m w = a * contactResidual L β i B F *
        mon L β F p m w B by unfold mon; ring, abs_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg (mon_nn hβ ..)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (res hβ hg hr hb hf i hi) ha)
      (mon_nn hβ ..)
  refine le_trans (add_le_add
    (avg_mono hu (g := fun B => d * mon L β F 1 2 v B) ?_)
    (avg_mono hv (g := fun B => 2 * d * mon L β F 2 1 u B + z * d * mon L β F 1 1 u B) ?_)) ?_
  · intro B hb hf
    simpa using he 1 2 v B hb hf 1 (.inl rfl) 1 zero_le_one
  · intro B hb hf
    simpa using add_le_add (he 2 1 u B hb hf 1 (.inl rfl) 2 (by norm_num))
      (he 1 1 u B hb hf 2 (.inr rfl) z ht)
  refine le_trans (add_le_add le_rfl (avg_sum L β hv _ _)) ?_
  rw [avg_mul _ _ _ _ hd, avg_mul _ _ _ _ (show 0 ≤ 2 * d by positivity),
    avg_mul _ _ _ _ (mul_nonneg ht hd)]
  refine (add_le_add (mul_le_mul_right (avg_mon hβ ho 1 2 hu hv) _)
    (add_le_add (mul_le_mul_right (avg_mon hβ ho 2 1 hv hu) _)
      (mul_le_mul_right (avg_mon hβ ho 1 1 hv hu) _))).trans ?_
  change ENNReal.ofReal d * common L β F 3 u v + (ENNReal.ofReal (2 * d) * common L β F 3 v u +
    ENNReal.ofReal (z * d) * common L β F 2 v u) ≤ _
  rw [common_symm L β F 3 hu hv, common_symm L β F 2 hu hv,
    show 3 * (R + 2) / flowG L β = d + 2 * d by unfold d; ring,
    ENNReal.ofReal_add hd (by positivity), ENNReal.ofReal_mul ht]
  simp only [add_mul, mul_add, ← add_assoc, z]
  exact le_trans (le_add_self (b := ENNReal.ofReal (2 * d) * ENNReal.ofReal (zetaReal L β) *
    common L β F 2 u v)) (le_of_eq (by ac_rfl))

/-! ### Rerooting with the additional exterior factor one plus normalized volume -/

private theorem piv_open {ω : Ω} {F : Finset Pt} {b : Pt} (c : Pt)
    (h : cluster ω b = (F : Set Pt)) : pivotalDist (openAt F ω) b c = pivotalDist ω b c := by
  have ha : ∀ e, meets F e → ω e = openAt F ω e := fun e he => by simp [openAt, he]
  have hb := cluster_eq_of_agree ha h
  unfold pivotalDist
  congr 1
  ext e
  have hu : Function.update ω e false ≤ ω := by
    intro a
    by_cases he : a = e <;> simp [he]
  have hs : cluster (Function.update ω e false) b ⊆ (F : Set Pt) :=
    (cluster_mono hu b).trans h.subset
  obtain ⟨S,hS⟩ := (F.finite_toSet.subset hs).exists_finset_coe
  have hd : cluster (Function.update (openAt F ω) e false) b = S := by
    refine cluster_eq_of_agree ?_ hS.symm
    rintro a ⟨x,hx,hxa⟩
    have hm : meets F a := ⟨x, hs (hS ▸ (show x ∈ (S : Set Pt) from hx)), hxa⟩
    by_cases he : a = e <;> simp [he, openAt, hm]
  simp only [pivotalBonds, mem_ofPred_eq, hb, h, hd, hS]
  by_cases hm : meets F e
  · rw [ha e hm]
  have he : cluster (Function.update ω e false) b = F :=
    cluster_eq_of_agree (fun a ha' => (Function.update_of_ne (show a ≠ e from
      fun he => hm (he ▸ ha')) _ _).symm) h
  simp [he]

noncomputable def W (z : ℝ) (A : Set Pt) : ℝ≥0∞ :=
  1 + (A.encard : ℝ≥0∞) * (ENNReal.ofReal z)⁻¹

noncomputable def hwgt (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (b c : Pt) :=
  Hm L β 2 F b c + (ENNReal.ofReal (zetaReal L β))⁻¹ * Hm L β 3 F b c

noncomputable def Zext (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (b c : Pt) :=
  exterior L F b c (fun A => W (zetaReal L β) A * (A.encard : ℝ≥0∞)^2)

private theorem integral_Zext (L : ℕ) (β : ℝ≥0) (F : Finset Pt) (b c : Pt) :
    ∫⁻ ω, Zext L β F b c ω ∂percolationMeasure L β = hwgt L β F b c := by
  let X (m : ℕ) := exterior L F b c (fun A => (A.encard : ℝ≥0∞)^m)
  have hm (m : ℕ) : Measurable (X m) :=
    measExt L F b c _ (Bridge.measurable_coe_encard.pow_const m)
  unfold hwgt Hm
  rw [← lintegral_const_mul _ (hm 3), ← lintegral_add_left (hm 2)]
  refine lintegral_congr fun ω => ?_
  simp only [Zext, X, exterior, ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_congr fun A => by unfold W; ring

noncomputable def test (t : ℕ → ℕ → ℝ≥0∞) (ω : Ω) (F : Finset Pt) (b c : Pt) :=
  t F.card (pivotalDist ω b c)

noncomputable def weighted (L : ℕ) (β : ℝ≥0) (t : ℕ → ℕ → ℝ≥0∞)
    (ω : Ω) (A F : Set Pt) :=
  W (zetaReal L β) A * GG L (test t) (fun _ => id) ω A F

private theorem sum_weighted (L : ℕ) (β : ℝ≥0) (t : ℕ → ℕ → ℝ≥0∞)
    {F : Finset Pt} {ω : Ω} (hc : cluster ω 0 = (F : Set Pt)) :
    (∑' A : {A : Set Pt // A ∈ clusters ω ∧ A ≠ (F : Set Pt)}, weighted L β t ω A F) =
      ∑ b ∈ F, ∑ c ∈ F, test t ω F b c * Zext L β F b c ω := by
  simp only [weighted, GG, finLift_coe, id_eq, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Zext, exterior, ← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ (tsum_congr_set_coe (fun A => test t ω F b c *
    (W (zetaReal L β) A * (A.encard : ℝ≥0∞)^2 * jmass L A b * jmass L A c))
      (clusters_ne_eq_clustersOff hc))
  exact tsum_congr fun A => by unfold wt jmass; ac_rfl

private theorem expand_root (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Ψ : Ω → Set Pt → ℝ≥0∞) (P : Finset Pt → Pt → Pt → Ω → ℝ≥0∞)
    (hm : ∀ F b c, Measurable (P F b c))
    (he : ∀ (ω : Ω) (F : Finset Pt), cluster ω 0 = (F : Set Pt) →
      Ψ ω F = ∑ b ∈ F, ∑ c ∈ F, P F b c ω) :
    rootBracket L β Ψ = ∑' F : Finset Pt,
      (∑ b ∈ F, ∑ c ∈ F, ∫⁻ ω in {ω | cluster ω 0 = (F : Set Pt)}, P F b c ω
        ∂percolationMeasure L β) / (F.card : ℝ≥0∞) := by
  let Q (F : Finset Pt) (ω : Ω) := (∑ b ∈ F, ∑ c ∈ F, P F b c ω) / (F.card : ℝ≥0∞)
  have hm' (F : Finset Pt) (b : Pt) : Measurable (fun ω => ∑ c ∈ F, P F b c ω) :=
    Finset.measurable_sum _ fun c _ => hm F b c
  have hm'' (F : Finset Pt) : Measurable (fun ω => ∑ b ∈ F, ∑ c ∈ F, P F b c ω) :=
    Finset.measurable_sum _ fun b _ => hm' F b
  have hQ (F : Finset Pt) : Measurable (Q F) := (hm'' F).div_const _
  unfold rootBracket
  rw [lintegral_congr_ae (ae_eq_tsum_indicator_of_finite hβ
    (fun ω A => Ψ ω A / (A.encard : ℝ≥0∞)) Q (fun ω F hc _ => by simp [he ω F hc, Q])),
    lintegral_tsum fun F => ((hQ F).indicator (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun F => ?_
  rw [lintegral_indicator (measurableSet_cluster_eq 0 _)]
  unfold Q
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (hm'' F), lintegral_finsetSum F fun b _ => hm' F b]
  exact congrArg (· * _) (Finset.sum_congr rfl fun b _ => lintegral_finsetSum F fun c _ => hm F b c)

-- The extra weight W is needed because the second-moment rerooting alone
-- does not include the third moment in the contact residual.
theorem transport (hβ : (β : ℝ≥0∞) < criticalIntensity L) (t : ℕ → ℕ → ℝ≥0∞) :
    rootBracket L β (fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, test t ω F b c * hwgt L β F b c) =
    rootBracket L β (fun ω A => ∑' F : {F : Set Pt // F ∈ clusters ω ∧ F ≠ A},
      weighted L β t ω A F) := by
  have hm (F : Finset Pt) (b c : Pt) : Measurable fun ω => test t ω F b c :=
    (measurable_of_countable (t F.card)).comp (Auxiliary107.pivotalDist_measurable b c)
  have hz (F : Finset Pt) (b c : Pt) : Measurable (Zext L β F b c) :=
    measExt _ _ _ _ _ ((measurable_const.add (Bridge.measurable_coe_encard.mul_const _)).mul
      (Bridge.measurable_coe_encard.pow_const 2))
  have hmt := pair_mt hβ (weighted L β t) (by
    intro z ω A B
    unfold weighted W
    rw [(add_left_injective z).injOn.encard_image, GG_shift]
    intro x η F b c
    simp only [id_eq, test, Finset.card_map, add_comm x b, add_comm x c, Auxiliary533.pivotal_shift])
    (fun A B => measurable_const.mul (measurable_GG (int := fun _ => id) (Φ := test t) hm A B))
  conv_rhs => unfold rootBracket; rw [hmt]
  rw [expand_root hβ _ (fun F b c ω => test t ω F b c * hwgt L β F b c)
    (fun F b c => (hm F b c).mul_const _) (fun _ _ _ => finLift_coe ..)]
  change _ = rootBracket L β (fun ω A => ∑' B : {B : Set Pt // B ∈ clusters ω ∧ B ≠ A},
    weighted L β t ω B A)
  rw [expand_root hβ _ (fun F b c ω => test t ω F b c * Zext L β F b c ω)
    (fun F b c => (hm F b c).mul (hz F b c)) (fun _ _ hc => sum_weighted L β t hc)]
  refine tsum_congr fun F => congrArg (· / _) (Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c _ => ?_)
  let S := {ω : Ω | cluster ω 0 = (F : Set Pt)}
  have hS : MeasurableSet S := measurableSet_cluster_eq 0 _
  have hi : ∀ ω, S.indicator (fun η => test t η F b c) ω =
      S.indicator (fun η => test t η F b c) (openAt F ω) := by
    intro ω
    have ha : ∀ e, meets F e → ω e = openAt F ω e := fun e he => by simp [openAt, he]
    have he : ω ∈ S ↔ openAt F ω ∈ S :=
      ⟨cluster_eq_of_agree ha, cluster_eq_of_agree fun e h => (ha e h).symm⟩
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (he.mp h)]
      have hc : cluster ω 0 = (F : Set Pt) := h
      have hbc := (cluster_eq_of_mem (hc.symm ▸ (show b ∈ (F : Set Pt) from hb) :
        b ∈ cluster ω 0)).trans hc
      simp only [test, piv_open c hbc]
    · simp [h, mt he.mpr h]
  have hj (ω : Ω) : Zext L β F b c ω = Zext L β F b c (closeAt F ω) := by
    exact tsum_congr_set_coe (fun A => W (zetaReal L β) A * (A.encard : ℝ≥0∞)^2 *
      jmass L A b * jmass L A c) (show clustersOff F ω = clustersOff F (closeAt F ω) by
      unfold clustersOff; rw [closeAt_closeAt])
  rw [lintegral_mul_const _ (hm F b c), ← integral_Zext,
    ← lintegral_indicator hS, ← lintegral_mul_separated L β F ((hm F b c).indicator hS)
      (hz F b c) hi hj, ← lintegral_indicator hS]
  exact lintegral_congr fun ω => by by_cases h : ω ∈ S <;> simp [h]

/-! ### Absorbing the inverse volume on the pivotal tail -/

theorem ratios {l α z r : ℝ} (hl : 0 < l) (hz : 0 ≤ z) (hr : 0 ≤ r) (s : ℕ) :
    (l ^ (-α) < r → z⁻¹ ≤ l ^ (2 * α) * (r / Real.sqrt z)^2) ∧
    (if l ^ (-α) < r then (1 : ℝ) else 0) ≤ l ^ ((s : ℝ) * α) * r ^ s := by
  have hp : 0 < l ^ α := Real.rpow_pos_of_pos hl _
  have aux (h : l ^ (-α) < r) (m : ℕ) : 1 ≤ l ^ ((m : ℝ) * α) * r ^ m := by
    rw [Real.rpow_neg hl.le] at h
    rw [mul_comm (m : ℝ), Real.rpow_mul hl.le, Real.rpow_natCast, ← mul_pow]
    exact one_le_pow₀ ((inv_lt_iff_one_lt_mul₀' hp).mp h).le
  refine ⟨fun h => ?_, by split; exact aux (by assumption) s; positivity⟩
  have hh := aux h 2
  push_cast at hh
  rw [div_pow, Real.sq_sqrt hz, ← mul_div_assoc, div_eq_mul_inv]
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hh (by positivity))

theorem scalar_tail {l α z a d B N : ℝ} (hl : 0 < l) (hz : 0 < z) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hB : 0 < B) (hN : 0 < N) (s j : ℕ) (h : l ^ (-α) * N < d) :
    let q := d / (N * Real.sqrt z)
    (1 + a) * (a / z * ((1 + z) * ((B / N) ^ j * d ^ j))) ≤
      (B ^ j * l ^ (((s + 2 : ℕ) : ℝ) * α)) *
        ((1 + a)^2 * (1 + z)^(s+j+1) * (1 + q)^(s+j+2)) := by
  intro q
  let r := d / N
  have hr : 0 ≤ r := div_nonneg hd hN.le
  have ht : l ^ (-α) < r := (lt_div_iff₀ hN).mpr h
  obtain ⟨hi, hs⟩ := ratios hl hz.le hr s (α := α)
  simp only [ht, ite_true] at hs
  have hq : 0 ≤ q := by unfold q; positivity
  have hi' : z⁻¹ ≤ l ^ (2 * α) * (1 + q)^2 := by
    refine (hi ht).trans ?_
    rw [show r / Real.sqrt z = q by unfold r q; simp only [div_eq_mul_inv, mul_inv]; ring]
    gcongr; linarith
  have hu : r ≤ (1 + z) * (1 + q) := by
    have he : r = Real.sqrt z * q := by
      have := Real.sqrt_pos.2 hz
      unfold r q; field_simp
    rw [he]
    have h1 : Real.sqrt z ≤ 1 + z := by nlinarith [Real.sq_sqrt hz.le, sq_nonneg (Real.sqrt z - 1)]
    gcongr; linarith
  have he : l ^ (((s + 2 : ℕ) : ℝ) * α) = l ^ ((s : ℝ) * α) * l ^ (2 * α) := by
    push_cast; rw [add_mul, Real.rpow_add hl]
  calc _ = B ^ j * (1 + a) * a * (1 + z) * z⁻¹ * r^j * 1 := by
            unfold r; rw [div_pow, div_pow]; ring
       _ ≤ B ^ j * (1 + a) * (1 + a) * (1 + z) * (l ^ (2 * α) * (1 + q)^2) *
          ((1 + z) * (1 + q))^j * (l ^ ((s : ℝ) * α) * ((1 + z) * (1 + q))^s) := by
            have hs' : 1 ≤ l ^ ((s : ℝ) * α) * ((1 + z) * (1 + q))^s :=
              hs.trans (by gcongr)
            gcongr; linarith
       _ = _ := by rw [he]; simp only [pow_add, mul_pow]; ring

end Z6.Auxiliary541
