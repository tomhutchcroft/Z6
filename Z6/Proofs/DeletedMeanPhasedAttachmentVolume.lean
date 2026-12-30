module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.FourierVarianceThresholds

/-!
# Mean attached Fourier volume after deletion

Group the sites of the attachment sum by exterior cluster, then compare the two exterior means
using the same finite set of possible attachment sites.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary543

private abbrev Site := Fin 6 → ℤ
private abbrev Space := EuclideanSpace ℝ (Fin 6)

private noncomputable def freq (w : Space) : UnitAddTorus (Fin 6) :=
  fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)

-- The phase computation specializes Z6.Defs.Sec10.phase_rescaledTorusFrequency.
private theorem phase (k : Space) (x : Site) :
    mFourier x (freq k) = F16.latticePhase k x := by
  rw [F16.latticePhase, mul_comm, real_inner_comm]
  simp only [mFourier, freq, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private theorem volume_mark (k : Space) (C : Set Site) :
    finLift (fourierVolume k) C =
      (((C.encard : ℝ≥0∞).toReal : ℂ)) * fourierMark (freq k) C := by
  by_cases h : C.Finite
  · obtain ⟨s, rfl⟩ := h.exists_finset_coe
    rw [finLift_coe, Auxiliary214.fourierMark_coe]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
      fourierVolume, phase]
    by_cases hs : s = ∅
    · simp [hs]
    · have hc := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hc), one_mul]
  · simp [finLift, h, Set.Infinite.encard_eq h]

private theorem mark_neg (k : Space) (C : Set Site) :
    fourierMark (freq (-k)) C = conj (fourierMark (freq k) C) := by
  simp only [fourierMark, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_tsum, phase]
  congr 1
  refine tsum_congr fun x => ?_
  rw [F16.latticePhase, F16.latticePhase, inner_neg_left, ← Complex.exp_conj]
  simp

private theorem operator_neg (L : ℕ) (β : ℝ≥0) (k : Space) (C : Set Site) :
    contactOperator L β (fourierMark (freq (-k))) C =
      conj (contactOperator L β (fourierMark (freq k)) C) := by
  by_cases h : C.Finite
  · obtain ⟨s, rfl⟩ := h.exists_finset_coe
    simp only [contactOperator, finLift_coe, map_mul, map_inv₀, Complex.conj_ofReal,
      ← integral_conj, Complex.conj_tsum, mark_neg]
  · simp [contactOperator, finLift, h]

private theorem rayleigh_neg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space)
    (hadj : volumeBiasedComplex L β (fun _ K => conj (fourierMark (freq k) K) *
        contactOperator L β (fourierMark (freq k)) K) =
      volumeBiasedComplex L β (fun _ K =>
        conj (contactOperator L β (fourierMark (freq k)) K) * fourierMark (freq k) K)) :
    markRayleigh L β (freq (-k)) = markRayleigh L β (freq k) := by
  have hphi : phi L β (freq (-k)) = phi L β (freq k) := by
    rw [← fourier_mark_norm hβ, ← fourier_mark_norm hβ]
    change volumeBiasedReal L β (fun C => ‖fourierMark (freq (-k)) C‖ ^ 2) =
      volumeBiasedReal L β (fun C => ‖fourierMark (freq k) C‖ ^ 2)
    simp only [mark_neg, Complex.norm_conj]
  rw [markRayleigh, markRayleigh, hphi, hadj]
  simp only [mark_neg, starRingEnd_self_apply, operator_neg, mul_comm]

-- The deleted set S can strictly contain the set B emitting the attachment weights.
private theorem partition (L : ℕ) (B S : Finset Site) (k : Space) (ω : Bond → Bool) :
    Summable (fun C : clustersOff S ω =>
      ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C) ∧
    (∑' C : clustersOff S ω, ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C) =
      ∑ x ∈ Auxiliary47.attachCandidates L B,
        (attachWeight L B x : ℂ) * finLift (fourierVolume k) (clusterOff S ω x) := by
  let g := fun x : Site =>
    (attachWeight L B x : ℂ) * finLift (fourierVolume k) (clusterOff S ω x)
  have hz (x) (hx : x ∉ Auxiliary47.attachCandidates L B) : g x = 0 := by
    simp [g, Auxiliary47.attachWeight_zero_of_notMem L B x hx]
  have hs : Summable g := summable_of_ne_finset_zero hz
  let site := fun p : Σ C : clustersOff S ω, C.1 => (p.2 : Site)
  have hcluster (p) : clusterOff S ω (site p) = p.1.1 := by
    rcases p with ⟨⟨C, y, hy, rfl⟩, x, hx⟩
    exact (clusterOff_of_notMem (Auxiliary49.not_mem_of_mem_cluster_closeAt hy hx) ω).trans
      (cluster_eq_of_mem hx)
  have hinj : Function.Injective site := by
    rintro ⟨C, x⟩ ⟨D, y⟩ h
    have he : C = D := Subtype.ext
      ((hcluster ⟨C, x⟩).symm.trans ((congrArg (clusterOff S ω) h).trans (hcluster ⟨D, y⟩)))
    subst D
    exact congrArg (Sigma.mk C) (Subtype.ext h : x = y)
  have hr : Function.support g ⊆ Set.range site := by
    intro x hx
    by_cases h : x ∈ S
    · exact (hx (by simp [g, clusterOff_of_mem h, finLift, fourierVolume])).elim
    exact ⟨⟨⟨cluster (closeAt S ω) x, x, h, rfl⟩, x, mem_cluster_self _ _⟩, rfl⟩
  let G := fun p : Σ C : clustersOff S ω, C.1 =>
    (attachWeight L B p.2 : ℂ) * finLift (fourierVolume k) p.1
  have hG : G = g ∘ site := by
    funext p
    simp only [Function.comp_apply, g, hcluster]
    rfl
  have hS : Summable G := hG.symm ▸ hs.comp_injective hinj
  have hfactor (C : clustersOff S ω) :
      (∑' y : C.1, G ⟨C, y⟩) = ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C := by
    simp only [G, tsum_mul_right, ← Complex.ofReal_tsum, Auxiliary49.mergeRate_finite_left]
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (attachWeight_nonneg ..)]
  simp_rw [← hfactor]
  refine ⟨hS.sigma, ?_⟩
  calc
    _ = ∑' p, G p := hS.tsum_sigma.symm
    _ = ∑' x, g x := by rw [hG]; exact hinj.tsum_eq hr
    _ = _ := tsum_eq_sum hz

-- Complex version of the indicator argument for off_mean in
-- Z6.Evolution.FourierAttachmentFixedSetDerivative.
private theorem site_mean {L : ℕ} {β : ℝ≥0} {S : Finset Site} {x : Site}
    (hmass : offMoment L β S 1 x < ⊤) (k : Space) :
    let μ := percolationMeasure L β
    let V := fun ω => finLift (fourierVolume k) (clusterOff S ω x)
    Integrable V μ ∧ HasSum
      (fun y => F16.latticePhase k y * ((twoPointOff L β S x y).toReal : ℂ))
      (∫ ω, V ω ∂μ) := by
  intro μ V
  have hmeas := Auxiliary47.measurable_clusterOff' S x
  have hcard := Bridge.measurable_coe_encard.comp hmeas
  have hm := hmass
  simp only [offMoment, pow_one] at hm
  have hfin : ∀ᵐ ω ∂μ, (clusterOff S ω x).Finite :=
    (ae_lt_top' hcard.aemeasurable hm.ne).mono fun _ hw =>
      Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hw)
  constructor
  · have hi := integrable_toReal_of_lintegral_ne_top hcard.aemeasurable hm.ne
    apply hi.mono' ((Auxiliary52.meas_finLift (fourierVolume k)).comp hmeas).aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    change ‖finLift (fourierVolume k) (clusterOff S ω x)‖ ≤
      ((clusterOff S ω x).encard : ℝ≥0∞).toReal
    rw [volume_mark, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary265.norm_fourierMark_le _ _)
  let E := fun y => {ω : Bond → Bool | y ∈ clusterOff S ω x}
  let f := fun y => (E y).indicator (fun _ => F16.latticePhase k y)
  have hE (y) : MeasurableSet (E y) := hmeas (measurableSet_mem y)
  have hi (y) : Integrable (f y) μ := (integrable_const _).indicator (hE y)
  have hs : Summable (fun y => ∫ ω, ‖f y ω‖ ∂μ) := by
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff] at hmass
    convert ENNReal.summable_toReal hmass.ne using 1
    funext y
    have he : (fun ω => ‖f y ω‖) = (E y).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : ω ∈ E y <;> simp [f, h, F16.latticePhase, Complex.norm_exp_I_mul_ofReal]
    rw [he, integral_indicator (hE y), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have heq : (∫ ω, V ω ∂μ) = ∫ ω, ∑' y, f y ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hfin] with ω hω
    dsimp only [V]
    rw [finLift, dite_eq_left hω, tsum_eq_sum (s := hω.toFinset)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      exact (Set.indicator_of_mem (show ω ∈ E y from hω.mem_toFinset.mp hy)
        (fun _ => F16.latticePhase k y)).symm
    · intro y hy
      exact Set.indicator_of_notMem (show ω ∉ E y from fun h => hy (hω.mem_toFinset.mpr h)) _
  rw [heq]
  have hterm (y) : (∫ ω, f y ω ∂μ) =
      F16.latticePhase k y * ((twoPointOff L β S x y).toReal : ℂ) := by
    dsimp only [f]
    rw [integral_indicator (hE y), setIntegral_const, Complex.real_smul, mul_comm]
    rfl
  simpa only [hterm] using hasSum_integral_of_summable_integral_norm hi hs

private theorem attachment_mean {L : ℕ} {β : ℝ≥0} (B S : Finset Site) (k : Space)
    (hmass : ∀ x, offMoment L β S 1 x < ⊤) :
    let μ := percolationMeasure L β
    let F := fun ω => ∑' C : clustersOff S ω,
      ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C
    Integrable F μ ∧
    (∫ ω, F ω ∂μ) = ∑ x ∈ Auxiliary47.attachCandidates L B,
      (attachWeight L B x : ℂ) * ∫ ω, finLift (fourierVolume k) (clusterOff S ω x) ∂μ := by
  intro μ F
  have hi (x) (_ : x ∈ Auxiliary47.attachCandidates L B) :
      Integrable (fun ω => (attachWeight L B x : ℂ) *
        finLift (fourierVolume k) (clusterOff S ω x)) μ :=
    (site_mean (hmass x) k).1.const_mul _
  dsimp only [F]
  simp_rw [(partition L B S k _).2]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul]

private theorem mean_difference {L : ℕ} {β : ℝ≥0} (B U : Finset Site) (k : Space)
    (hB : ∀ x, offMoment L β B 1 x < ⊤)
    (hU : ∀ x, offMoment L β (B ∪ U) 1 x < ⊤) :
    let μ := percolationMeasure L β
    (∫ ω, ∑' C : clustersOff B ω, ((mergeRate L B C).toReal : ℂ) *
        finLift (fourierVolume k) C ∂μ) -
      (∫ ω, ∑' C : clustersOff (B ∪ U) ω, ((mergeRate L B C).toReal : ℂ) *
        finLift (fourierVolume k) C ∂μ) =
      ∑' x, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x k := by
  intro μ
  rw [(attachment_mean B B k hB).2, (attachment_mean B (B ∪ U) k hU).2,
    ← Finset.sum_sub_distrib, tsum_eq_sum (s := Auxiliary47.attachCandidates L B)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub, phasedDeletionIncrement]
    congr 1
    simp only [Complex.ofReal_sub, mul_sub]
    exact ((site_mean (hB x) k).2.sub (site_mean (hU x) k).2).tsum_eq.symm
  · intro x hx
    simp [Auxiliary47.attachWeight_zero_of_notMem L B x hx]

private theorem original_mean {L : ℕ} {β : ℝ≥0} (B : Finset Site) (k : Space)
    (hpos : 0 < flowG L β * chiReal L β * B.card) :
    (∫ ω, ∑' C : clustersOff B ω,
        ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C
        ∂percolationMeasure L β) =
      ((flowG L β * chiReal L β * B.card : ℝ) : ℂ) *
        contactOperator L β (fourierMark (freq k)) B := by
  rw [contactOperator, finLift_coe, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => tsum_congr fun C => ?_
  rw [volume_mark]
  ring

end Auxiliary543

open Auxiliary543

set_option linter.unusedVariables false in
/-- The operator residual at negative frequency has the same Rayleigh coefficient by symmetry. -/
theorem deleted_mean_phased_attachment_volume_of_inputs
    (h_contactOperator_self_adjoint : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
        (f g : Set (Fin 6 → ℤ) → ℂ)
        (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
        (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
        (hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
        (hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
        volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
            volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
        volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
          ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
            rootBracketComplex L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (((A.encard : ℝ≥0∞).toReal : ℂ) *
                    ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                    ((mergeRate L A B).toReal : ℂ)) *
                  (conj (f A) * g B)))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
        percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
          percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
            percolationMeasure L β (closeAt A ⁻¹' E))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
        let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ C) m x)
        let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
        let Lm := ℓ.toReal / normalizer
        let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
        (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
        ℓ < ⊤ ∧
        Summable (fun x => attachWeight L A x *
          ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
        ℓ.toReal = ∑' x, attachWeight L A x *
          ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
        0 ≤ ℓ.toReal ∧
        mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
        (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (h_phased_attachment_deletion_loss_bound : ∀
        (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (B U : Finset (Fin 6 → ℤ)) (hBU : Disjoint B U) (hB : B.Nonempty),
        let f (k : EuclideanSpace ℝ (Fin 6)) :=
          fun x => (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)
        let unit := flowG L β * chiReal L β * B.card
        let loss := fun k => (∑' x, f k x) / (unit : ℂ)
        let μ := percolationMeasure L β
        (∀ x y, twoPointOff L β (B ∪ U) x y ≤ twoPointOff L β B x y ∧
          twoPointOff L β B x y - twoPointOff L β (B ∪ U) x y =
            μ {ω | y ∈ clusterOff B ω x ∧ y ∉ clusterOff (B ∪ U) ω x}) ∧
        0 < unit ∧ (∀ k, Summable (f k) ∧ ‖loss k‖ ≤ contactLoss L β 1 B U ∧
          (unit : ℂ) * loss k = ∑' x, f k x) ∧
        loss 0 = (contactLoss L β 1 B U : ℂ))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B U : Finset (Fin 6 → ℤ)) (hBU : Disjoint B U) (hB : B.Nonempty)
    (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (w : Space) : UnitAddTorus (Fin 6) := fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
      (gx * B.card : ℝ)
    let terms (ω : Bond → Bool) := fun C : clustersOff (U ∪ B) ω =>
      ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume (-k)) C
    (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' C, terms ω C) μ ∧
    (∫ ω, ∑' C, terms ω C ∂μ) =
      (gx : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B +
        (B.card : ℂ) * (markResidual L β (θ (-k)) B - del)) := by
  -- The exterior law is already explicit on both sides of this identity.
  clear h_cluster_conditioning_indep
  intro Site Space μ gx θ del terms
  have hmass := (h_exterior_deletion_loss_nonneg L hL β hβ B U hBU 1 le_rfl).1
  have h0 := fun x => (hmass x).2
  have h1 := fun x => (hmass x).1.trans_lt (hmass x).2
  have h2 : ∀ x, offMoment L β (U ∪ B) 1 x < ⊤ := by
    rw [Finset.union_comm]
    exact h1
  refine ⟨ae_of_all _ fun ω => (partition L B (U ∪ B) (-k) ω).1,
    (attachment_mean B (U ∪ B) (-k) h2).1, ?_⟩
  have hbound := h_phased_attachment_deletion_loss_bound L hL β hβ B U hBU hB
  have hdel : ((gx * B.card : ℝ) : ℂ) * del =
      ∑' x, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k) :=
    (hbound.2.2.1 k).2.2
  have hd := mean_difference B U (-k) h0 h1
  dsimp only at hd
  rw [original_mean B (-k) hbound.2.1, ← hdel, Finset.union_comm B U] at hd
  have hs : volumeBiased L β (fun K => (‖fourierMark (θ k) K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    rw [← Auxiliary265.volumeBiased_one hβ]
    refine Auxiliary265.volumeBiased_mono' fun K => ?_
    have h : ‖fourierMark (θ k) K‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      simpa using Auxiliary265.norm_fourierMark_le (θ k) K
    exact pow_le_one₀ zero_le (by exact_mod_cast h)
  have hadj := (h_contactOperator_self_adjoint L hL β hβ (θ k)
    _ _ (Auxiliary417.isCov_all (θ k)) (Auxiliary417.isCov_all (θ k)) hs hs).1
  have hr : markRayleigh L β (θ (-k)) = markRayleigh L β (θ k) :=
    rayleigh_neg hβ k hadj
  have hv : fourierVolume (-k) B = (B.card : ℂ) * fourierMark (θ (-k)) B := by
    have h := volume_mark (-k) B
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, Complex.ofReal_natCast] at h
    exact h
  refine (eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp hd).symm).trans ?_
  rw [markResidual, hr, hv]
  rw [show freq (-k) = θ (-k) from rfl, show flowG L β * chiReal L β = gx from rfl,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

end Z6
