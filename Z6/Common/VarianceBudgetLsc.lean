module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.PhiBounds
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.FourierResidualEstimatesAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Lower semicontinuity of the variance budget

On each compact subcritical interval, use the attachment normalization also at zero. After
centering, sum the nonnegative contributions of individual finite root clusters.
-/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary928

private abbrev Site := Fin 6 → ℤ
private abbrev Freq := UnitAddTorus (Fin 6)

variable {L : ℕ} {b : ℝ≥0}

private theorem subcrit (hb : (b : ℝ≥0∞) < criticalIntensity L) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) : (t.toNNReal : ℝ≥0∞) < criticalIntensity L :=
  (ENNReal.coe_le_coe.mpr (show t.toNNReal ≤ b by
    simpa using Real.toNNReal_le_toNNReal ht.2)).trans_lt hb

private theorem from_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (h : ∀ β : ℝ≥0, β ≤ b → ∃ v, HasDerivWithinAt f v (Ici 0) β) :
    ContinuousOn f (Icc (0 : ℝ) b) := by
  intro t ht
  obtain ⟨v, hv⟩ := h t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2)
  rw [Real.coe_toNNReal _ ht.1] at hv
  exact hv.continuousWithinAt.mono Icc_subset_Ici_self

/-- Consequences of the four inputs on a single compact interval. -/
private structure Window (L : ℕ) (b : ℝ≥0) : Prop where
  range : 1 ≤ L
  sub : (b : ℝ≥0∞) < criticalIntensity L
  param : ∀ (F : ℝ → Set Site → ℂ) (C : ℝ),
    (∀ t ∈ Icc (0 : ℝ) b, ∀ A : Set Site, A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * (A.encard : ℝ≥0∞).toReal) →
    (∀ A : Finset Site, ContinuousOn (fun t => F t A) (Icc (0 : ℝ) b)) →
    ContinuousOn (fun t : ℝ => ∫ ω, F t (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (Icc (0 : ℝ) b)
  attach : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ A : Finset Site,
    ContinuousOn (fun t : ℝ => (attachMoment L t.toNNReal A k).toReal) (Icc (0 : ℝ) b) ∧
    ∀ t ∈ Icc (0 : ℝ) b, ‖(attachMoment L t.toNNReal A k).toReal‖ ≤ C * A.card
  exterior : ∀ (F : Set Site → ℂ),
    (∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ (A.encard : ℝ≥0∞).toReal) →
    ∀ (U : Finset Site) (x : Site), x ∉ U →
    ContinuousOn (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) x)
      ∂percolationMeasure L t.toNNReal) (Icc (0 : ℝ) b)
  fixed : ∀ (k : ℕ), 1 ≤ k → ∀ (F : Set Site → ℝ),
    (∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ (A.encard : ℝ≥0∞).toReal ^ k) →
    ContinuousOn (fun t : ℝ => ∫ ω, F (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (Icc (0 : ℝ) b)

namespace Window

variable (w : Window L b)
include w

private theorem sc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    (t.toNNReal : ℝ≥0∞) < criticalIntensity L := subcrit w.sub ht

private theorem chi_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    0 < chiReal L t.toNNReal := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using w.sc ht)

private theorem g_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    0 < flowG L t.toNNReal := Auxiliary243.flowG_pos w.range (w.sc ht)

private theorem moment_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) (k : ℕ) :
    0 < (volumeMoment L t.toNNReal k).toReal := by
  refine ENNReal.toReal_pos ?_ (volumeMoment_lt_top (w.sc ht) k).ne
  have he : (1 : ℝ≥0∞) ≤ volumeMoment L t.toNNReal k := by
    calc
      _ = ∫⁻ _ω : Bond → Bool, (1 : ℝ≥0∞) ∂percolationMeasure L t.toNNReal := by simp
      _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (one_le_encard_cluster ω)
  exact (zero_lt_one.trans_le he).ne'

private theorem moment (k : ℕ) (hk : 1 ≤ k) :
    ContinuousOn (fun t : ℝ => (volumeMoment L t.toNNReal k).toReal) (Icc (0 : ℝ) b) := by
  refine (w.fixed k hk (fun A => (A.encard : ℝ≥0∞).toReal ^ k) (fun A _ _ => ?_)).congr ?_
  · exact (Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg k)).le
  intro t ht
  have hm := measurable_encard_cluster.pow_const k
  have hf := (volumeMoment_lt_top (w.sc ht) k).ne
  simpa only [volumeMoment, ENNReal.toReal_pow] using
    (integral_toReal hm.aemeasurable (ae_lt_top hm hf)).symm

private theorem chi :
    ContinuousOn (fun t : ℝ => chiReal L t.toNNReal) (Icc (0 : ℝ) b) := by
  simpa only [volumeMoment_one, chiReal_coe] using w.moment 1 le_rfl

private theorem real_param (F : ℝ → Set Site → ℝ) (C : ℝ)
    (hF : ∀ t ∈ Icc (0 : ℝ) b, ∀ A : Set Site, A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * (A.encard : ℝ≥0∞).toReal)
    (hc : ∀ A : Finset Site, ContinuousOn (fun t => F t A) (Icc (0 : ℝ) b)) :
    ContinuousOn (fun t : ℝ => ∫ ω, F t (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (Icc (0 : ℝ) b) := by
  have h := w.param (fun t A => (F t A : ℂ)) C
    (fun t ht A hf hn => by simpa only [Complex.norm_real] using hF t ht A hf hn)
    (fun A => Complex.continuous_ofReal.comp_continuousOn (hc A))
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using
    Complex.continuous_re.comp_continuousOn h

end Window

private theorem deriv_eq {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    derivWithin (chiReal L) (Ici 0) β =
      ∫ ω, finLift (fun A => (attachMoment L β A 1).toReal) (cluster ω 0)
        ∂percolationMeasure L β := by
  obtain ⟨hf, hd, he, _⟩ := attachment_normalization hL hβ
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg), he]
  rw [he] at hf
  let F := finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1
  have hm := aemeasurable_comp_cluster' hβ (fun A => F A / (A.encard : ℝ≥0∞))
  rw [clusterAverage, ← integral_toReal hm (ae_lt_top' hm hf.ne)]
  apply integral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω h
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp h)).exists_finset_coe
  have hp := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  rw [← hA, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hp
  simp only [F, ← hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [mul_comm, ENNReal.mul_div_cancel_right hp (ENNReal.natCast_ne_top _)]

namespace Window

variable (w : Window L b)
include w

private theorem g :
    ContinuousOn (fun t : ℝ => flowG L t.toNNReal) (Icc (0 : ℝ) b) := by
  obtain ⟨C, hC⟩ := w.attach 1 le_rfl
  have h := w.real_param (fun t => finLift fun A => (attachMoment L t.toNNReal A 1).toReal)
    C (by
      intro t ht A hA _
      obtain ⟨s, rfl⟩ := hA.exists_finset_coe
      simpa only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast] using (hC s).2 t ht)
    (fun A => by simpa only [finLift_coe] using (hC A).1)
  refine (h.div (w.chi.pow 2) (fun t ht => pow_ne_zero _ (w.chi_pos ht).ne')).congr ?_
  intro t ht
  simp only [flowG, deriv_eq w.range (w.sc ht), Pi.div_apply, Pi.pow_apply]

private theorem inv_bound :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) b, (flowG L t.toNNReal)⁻¹ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (w.g.inv₀ fun t ht => (w.g_pos ht).ne')
  exact ⟨C, fun t ht => (le_abs_self _).trans (hC t ht)⟩

private theorem rate (k : ℕ) (hk : 1 ≤ k) (A : Finset Site) :
    ContinuousOn (fun t : ℝ => attachRate L t.toNNReal k A) (Icc (0 : ℝ) b) := by
  by_cases ha : A.card = 0
  · simp only [attachRate, ha, Nat.cast_zero, mul_zero, zero_mul, div_zero]
    exact continuousOn_const
  obtain ⟨_, h⟩ := w.attach k hk
  exact (h A).1.div ((w.g.mul continuousOn_const).mul (w.moment k hk)) fun t ht =>
    mul_ne_zero (mul_ne_zero (w.g_pos ht).ne' (Nat.cast_ne_zero.mpr ha))
      (w.moment_pos ht k).ne'

private theorem rate_mean (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 2) :
    ContinuousOn (fun t : ℝ => volumeBiasedReal L t.toNNReal
      (finLift (attachRate L t.toNNReal k))) (Icc (0 : ℝ) b) := by
  obtain ⟨C, hC⟩ := w.inv_bound
  unfold volumeBiasedReal
  refine ContinuousOn.div (w.real_param
    (fun t A => (A.encard : ℝ≥0∞).toReal * finLift (attachRate L t.toNNReal k) A)
    C ?_ ?_) w.chi (fun t ht => (w.chi_pos ht).ne')
  · intro t ht A hf hn
    obtain ⟨s, rfl⟩ := hf.exists_finset_coe
    have hs := first_second_attach_rate_bounds w.range (w.sc ht) s
      (Finset.coe_nonempty.mp hn)
    have hnonneg : 0 ≤ attachRate L t.toNNReal k s :=
      div_nonneg ENNReal.toReal_nonneg (mul_nonneg
        (mul_nonneg (w.g_pos ht).le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
    rw [finLift_coe, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg hnonneg, mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hC t ht)) ENNReal.toReal_nonneg
    interval_cases k
    · exact hs.1
    · exact hs.2.2
  · intro A
    simp only [finLift_coe]
    exact continuousOn_const.mul (w.rate k hk A)

private theorem probability (A : Finset Site) :
    ContinuousOn (fun t : ℝ => (percolationMeasure L t.toNNReal).real
      {ω | cluster ω 0 = (A : Set Site)}) (Icc (0 : ℝ) b) := by
  classical
  refine (w.fixed 1 le_rfl (fun K => if K = (A : Set Site) then 1 else 0) ?_).congr ?_
  · intro K hK hn
    obtain ⟨s, rfl⟩ := hK.exists_finset_coe
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
      pow_one]
    split
    · rw [norm_one]
      exact_mod_cast Finset.card_pos.mpr (Finset.coe_nonempty.mp hn)
    · rw [norm_zero]
      positivity
  · intro t _
    dsimp only
    rw [← integral_indicator_one (measurableSet_cluster_eq 0 (A : Set Site))]
    simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]

/-- Sum the normalized masses directly in the extended nonnegative reals. -/
private theorem lower (F : ℝ → Set Site → ℝ≥0∞) (f : Finset Site → ℝ → ℝ)
    (he : ∀ (A : Finset Site) (t : ℝ), F t A = ENNReal.ofReal (f A t))
    (hc : ∀ A, ContinuousOn (f A) (Icc (0 : ℝ) b)) :
    LowerSemicontinuousOn (fun t : ℝ => volumeBiased L t.toNNReal (F t))
      (Icc (0 : ℝ) b) := by
  let term (A : Finset Site) (t : ℝ) :=
    ENNReal.ofReal ((percolationMeasure L t.toNNReal).real {ω | cluster ω 0 = (A : Set Site)} *
      (A.card * f A t) / chiReal L t.toNNReal)
  have hterm (A : Finset Site) : LowerSemicontinuousOn (term A) (Icc (0 : ℝ) b) := by
    apply ContinuousOn.lowerSemicontinuousOn
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((w.probability A).mul (continuousOn_const.mul (hc A))).div w.chi
        (fun t ht => (w.chi_pos ht).ne'))
  intro x hx
  refine LowerSemicontinuousWithinAt.congr_of_eventuallyEq
    (lowerSemicontinuousOn_tsum hterm x hx) hx ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := w.sc ht
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum h
    (fun A => (A.encard : ℝ≥0∞) * F t A), div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro A
  dsimp only [term, Measure.real]
  rw [ENNReal.ofReal_div_of_pos (w.chi_pos ht), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top h).ne,
    he, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]

private theorem eta (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 2) :
    LowerSemicontinuousOn (fun t : ℝ => volumeBiased L t.toNNReal (finLift fun A =>
      ENNReal.ofReal ((attachRate L t.toNNReal k A -
        volumeBiasedReal L t.toNNReal (finLift (attachRate L t.toNNReal k))) ^ 2)))
      (Icc (0 : ℝ) b) := by
  apply w.lower _ (fun A t => (attachRate L t.toNNReal k A -
    volumeBiasedReal L t.toNNReal (finLift (attachRate L t.toNNReal k))) ^ 2)
  · exact fun A t => finLift_coe _ A
  exact fun A => ((w.rate k hk A).sub (w.rate_mean k hk hle)).pow 2

end Window

private theorem mark_mass (θ : Freq) (B : Set Site) :
    ((B.encard : ℝ≥0∞).toReal : ℂ) * fourierMark θ B =
      finLift (fun C => ∑ y ∈ C, mFourier y θ) B := by
  by_cases hB : B.Finite
  · obtain ⟨A, rfl⟩ := hB.exists_finset_coe
    rw [Auxiliary214.fourierMark_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    by_cases ha : A = ∅
    · simp [ha]
    have hn : ((A.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · simp [Set.encard_eq_top_iff.mpr hB, finLift, hB]

private theorem contact_sum {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (A : Finset Site) :
    let F := finLift fun C => ∑ y ∈ C, mFourier y θ
    contactOperator L β (fourierMark θ) A =
      ((flowG L β * chiReal L β * A.card : ℝ) : ℂ)⁻¹ *
        ∑ x ∈ Auxiliary47.attachCandidatesOff L A, (attachWeight L A x : ℂ) *
          ∫ ω, F (cluster (closeAt A ω) x) ∂percolationMeasure L β := by
  intro F
  have he (ω : Bond → Bool) :
      (∑' B : clustersOff A ω, (((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * fourierMark θ B) =
      ∑ x ∈ Auxiliary47.attachCandidatesOff L A,
        (attachWeight L A x : ℂ) * F (cluster (closeAt A ω) x) := by
    have h := Auxiliary875.off_rows L A ω F
    simp only [Complex.real_smul] at h
    rw [tsum_eq_sum (s := Auxiliary47.attachCandidatesOff L A) (f := fun x : ↥((A : Set Site)ᶜ) =>
      (attachWeight L A x : ℂ) * F (cluster (closeAt A ω) x))
      (fun x hx => by rw [Auxiliary47.attachWeight_zero_of_notMem_off L A x hx]; simp)] at h
    refine Eq.trans (tsum_congr fun B => ?_) h
    rw [mul_comm _ ((mergeRate L A B).toReal : ℂ), mul_assoc, mark_mass]
  rw [contactOperator, finLift_coe]
  congr 1
  simp_rw [he]
  have hi (x : {x : Site // x ∉ A}) :
      Integrable (fun ω => F (cluster (closeAt A ω) x)) (percolationMeasure L β) := by
    simpa only [clusterOff_of_notMem x.property] using (Auxiliary875.off_fourier_expectation hβ θ A x).1
  rw [integral_finsetSum _ fun x _ => (hi x).const_mul _]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

namespace Window

variable (w : Window L b)
include w

private theorem contact (θ : Freq) (A : Finset Site) :
    ContinuousOn (fun t : ℝ => contactOperator L t.toNNReal (fourierMark θ) A)
      (Icc (0 : ℝ) b) := by
  by_cases hA : A.card = 0
  · simp only [contactOperator, finLift_coe, hA, Nat.cast_zero, mul_zero, Complex.ofReal_zero,
      inv_zero, zero_mul]
    exact continuousOn_const
  let F := finLift fun C => ∑ y ∈ C, mFourier y θ
  have hF (B : Set Site) (_hf : B.Finite) (_hn : B.Nonempty) :
      ‖F B‖ ≤ (B.encard : ℝ≥0∞).toReal := by
    unfold F
    rw [← mark_mass, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary265.norm_fourierMark_le θ B)
  have hd : ContinuousOn (fun t : ℝ =>
      ((flowG L t.toNNReal * chiReal L t.toNNReal * A.card : ℝ) : ℂ)⁻¹)
      (Icc (0 : ℝ) b) := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      ((w.g.mul w.chi).mul_const (A.card : ℝ))).inv₀ ?_
    intro t ht
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (w.g_pos ht).ne' (w.chi_pos ht).ne') (Nat.cast_ne_zero.mpr hA))
  have hs := continuousOn_finsetSum (Auxiliary47.attachCandidatesOff L A) fun x _ =>
    (w.exterior F hF A x x.property).const_mul (attachWeight L A x : ℂ)
  exact (hd.mul hs).congr fun t ht => contact_sum (w.sc ht) θ A

private theorem phi_cont (θ : Freq) :
    ContinuousOn (fun t : ℝ => phi L t.toNNReal θ) (Icc (0 : ℝ) b) := by
  have h := w.real_param (fun _ B => (B.encard : ℝ≥0∞).toReal * ‖fourierMark θ B‖ ^ 2)
    1 (fun _ _ B _ _ => by
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)), one_mul]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (pow_le_one₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ B))) (fun _ => continuousOn_const)
  exact (h.div w.chi fun t ht => (w.chi_pos ht).ne').congr
    fun t ht => (fourier_mark_norm (w.sc ht) θ).symm

private theorem rayleigh (θ : Freq) :
    ContinuousOn (fun t : ℝ => markRayleigh L t.toNNReal θ) (Icc (0 : ℝ) b) := by
  obtain ⟨C, hC⟩ := w.inv_bound
  have h := w.param (fun t B => ((B.encard : ℝ≥0∞).toReal : ℂ) *
    (conj (fourierMark θ B) * contactOperator L t.toNNReal (fourierMark θ) B)) C
    (by
      intro t ht B _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        norm_mul, RCLike.norm_conj, mul_comm]
      have hu := Auxiliary214.norm_contactOperator_fourierMark_le w.range (w.sc ht) θ B
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ B)).trans
          (hu.trans (hC t ht))) ENNReal.toReal_nonneg)
    (fun A => continuousOn_const.mul (continuousOn_const.mul (w.contact θ A)))
  unfold markRayleigh volumeBiasedComplex
  refine (h.div (Complex.continuous_ofReal.comp_continuousOn w.chi)
    (fun t ht => Complex.ofReal_ne_zero.mpr (w.chi_pos ht).ne')).div
    (Complex.continuous_ofReal.comp_continuousOn (w.phi_cont θ)) ?_
  intro t ht
  have hp := phi_bounds w.range (w.sc ht) θ
  exact Complex.ofReal_ne_zero.mpr (hp.2.2.1.trans_le hp.2.2.2).ne'

private theorem mark (θ : Freq) :
    LowerSemicontinuousOn (fun t : ℝ => markVariance L t.toNNReal θ) (Icc (0 : ℝ) b) := by
  unfold markVariance
  refine w.lower _ (fun A t => ‖markResidual L t.toNNReal θ A‖ ^ 2)
    (fun A t => (Auxiliary214.ofReal_norm_sq _).symm) ?_
  intro A
  exact ((w.contact θ A).sub ((w.rayleigh θ).mul_const (fourierMark θ A))).norm.pow 2

private theorem budget :
    LowerSemicontinuousOn
      (fun t : ℝ => eta1 L t.toNNReal + eta2 L t.toNNReal +
        ⨆ θ : UnitAddTorus (Fin 6), markVariance L t.toNNReal θ)
      (Icc (0 : ℝ) b) :=
  ((w.eta 1 le_rfl (by decide)).add (w.eta 2 (by decide) le_rfl)).add
    (lowerSemicontinuousOn_iSup w.mark)

end Window
end Auxiliary928
end Z6

public section

namespace Z6.Common.ParametricScore

open Auxiliary928

set_option linter.unusedVariables false in
/-- Lower semicontinuity of the provisional variance budget on the subcritical interval, including
zero. -/
theorem variance_budget_lowerSemicontinuousOn_of_inputs
    (h_rootScore_param_continuousOn : ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    (F : ℝ → Set (Fin 6 → ℤ) → ℂ) (C : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hcont : ∀ A : Finset (Fin 6 → ℤ), ContinuousOn (fun t => F t A) (Set.Icc 0 (b : ℝ))),
    ContinuousOn
      (fun t : ℝ => ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (Set.Icc 0 (b : ℝ)))
    (h_attachMoment_hasDerivWithinAt : ∀ (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : 1 ≤ k)
    (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L),
    ∃ C : ℝ, ∀ (A : Finset (Fin 6 → ℤ)),
      let flux := fun t : ℝ =>
        ∑' x : {x : Fin 6 → ℤ // x ∉ A}, attachWeight L A x *
          ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) //
                B ∈ clustersOff A ω ∧ B ≠ cluster (closeAt A ω) (x : Fin 6 → ℤ)},
              (mergeRate L (cluster (closeAt A ω) (x : Fin 6 → ℤ)) B).toReal *
                ((((cluster (closeAt A ω) (x : Fin 6 → ℤ) ∪ B).encard : ℝ≥0∞).toReal) ^ k -
                  (((cluster (closeAt A ω) (x : Fin 6 → ℤ)).encard : ℝ≥0∞).toReal) ^ k)
            ∂percolationMeasure L t.toNNReal
      (∀ β : ℝ≥0, β ≤ b →
        HasDerivWithinAt (fun t : ℝ => (attachMoment L t.toNNReal A k).toReal) (flux β)
          (Set.Ici 0) (β : ℝ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) b, ‖flux t‖ ≤ C * A.card) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) b, ‖(attachMoment L t.toNNReal A k).toReal‖ ≤ C * A.card) ∧
      ContinuousOn flux (Set.Icc 0 (b : ℝ)))
    (h_rootScoreOffComplex_hasDerivWithinAt : ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (F : Set (Fin 6 → ℤ) → ℂ) (K : ℝ)
    (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    HasDerivWithinAt
      (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
          ((mergeRate L (cluster (closeAt U ω) x) B).toReal : ℂ) *
            (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
        ∂percolationMeasure L β)
      (Set.Ici 0) (β : ℝ))
    (h_rootScore_hasDerivWithinAt : ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (F : Set (Fin 6 → ℤ) → ℝ) (K : ℝ)
    (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    HasDerivWithinAt (fun t : ℝ => ∫ ω, F (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (mergeRate L (cluster ω 0) B).toReal * (F (cluster ω 0 ∪ B) - F (cluster ω 0))
        ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ))
    {L : ℕ} (hL : 1 ≤ L) :
    LowerSemicontinuousOn
      (fun b : ℝ => eta1 L b.toNNReal + eta2 L b.toNNReal +
        ⨆ θ : UnitAddTorus (Fin 6), markVariance L b.toNNReal θ)
      {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  intro x hx
  obtain ⟨b, hxb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx.2
  have hlt := (ENNReal.ofReal_lt_coe_iff hx.1).mp hxb
  have w : Window L b := by
    refine ⟨hL, hb, ?_, ?_, ?_, ?_⟩
    · intro F C hF hc
      have he (ω : Bond → Bool) : closeAt ∅ ω = ω := by
        funext e
        simp [closeAt]
      simpa only [he] using h_rootScore_param_continuousOn L hL 1 le_rfl b hb ∅ 0
        (Finset.notMem_empty _) F C (by simpa only [pow_one] using hF) hc
    · intro k hk
      obtain ⟨C, hC⟩ := h_attachMoment_hasDerivWithinAt L hL k hk b hb
      exact ⟨C, fun A => ⟨from_right _ fun β hβ => ⟨_, (hC A).1 β hβ⟩, (hC A).2.2.1⟩⟩
    · intro F hF U y hy
      refine from_right _ fun β hβ => ⟨_, h_rootScoreOffComplex_hasDerivWithinAt
        L hL 1 le_rfl F 1 ?_ U y hy β ((ENNReal.coe_le_coe.mpr hβ).trans_lt hb)⟩
      simpa only [one_mul, pow_one] using hF
    · intro k hk F hF
      refine from_right _ fun β hβ => ⟨_, h_rootScore_hasDerivWithinAt
        L hL k hk F 1 ?_ β ((ENNReal.coe_le_coe.mpr hβ).trans_lt hb)⟩
      simpa only [one_mul] using hF
  intro r hr
  refine (w.budget x ⟨hx.1, hlt.le⟩ r hr).filter_mono (nhdsWithin_le_of_mem ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)]
    with t ht ht'
  exact ⟨ht.1, ht'⟩

end Z6.Common.ParametricScore

end
