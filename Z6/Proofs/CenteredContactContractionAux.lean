module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import TauCeti.Analysis.Fourier.Monomial
import Z6.Foundations.RootedLaw
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# Centered contact contraction: truncation and covariance helpers

A mark that is bounded almost everywhere for the rooted law is replaced by its truncation to the
good finite sets; the contact operator does not see the difference, and the truncation is bounded
everywhere. The contact operator of a covariant mark is covariant.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary1020

abbrev Site := Fin 6 → ℤ

variable {L : ℕ} {β : ℝ≥0}

theorem aemeasurable_rootedLaw {α : Type*} [MeasurableSpace α] (L : ℕ) (β : ℝ≥0)
    (F : Set Site × Site → α) : AEMeasurable F (rootedLaw L β) := by
  rw [rootedLaw, aemeasurable_sum_measure_iff]
  intro i
  by_cases h : (percolationMeasure L β {ω | cluster ω 0 = (i.1 : Set Site) ∧
      i.2 ∈ cluster ω 0} / susceptibility L β) = 0
  · rw [h, zero_smul]
    exact aemeasurable_zero_measure
  · rw [aemeasurable_smul_measure_iff h]
    exact aemeasurable_dirac

/-- Bad finite clusters have probability zero when the mark is bounded for the rooted law. -/
theorem measure_cluster_eq_zero_of_bad (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (N : Set Site → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hbd : eLpNorm (fun p : Set Site × Site => N p.1) ⊤ (rootedLaw L β) ≤ ENNReal.ofReal c)
    (A : Finset Site) (hA : c < ‖N (A : Set Site)‖) :
    percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} = 0 := by
  have hae : ∀ᵐ p ∂rootedLaw L β, ‖N p.1‖ₑ ≤ ENNReal.ofReal c := by
    have h := eNorm_ae_le_eLpNormEssSup (fun p : Set Site × Site => N p.1) (rootedLaw L β)
    have hms : AEStronglyMeasurable (fun p : Set Site × Site => N p.1) (rootedLaw L β) :=
      (aemeasurable_rootedLaw L β _).aestronglyMeasurable
    rw [eLpNorm_exponent_top hms] at hbd
    filter_upwards [h] with p hp using hp.trans hbd
  have hZ := ae_iff.1 hae
  by_cases hne : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := percolationMeasure L β))
    have h0 : (0 : Site) ∈ cluster ω 0 := mem_cluster_self ω 0
    have hω' : cluster ω 0 = ((∅ : Finset Site) : Set Site) := hω
    rw [hω'] at h0
    exact absurd h0 (by simp)
  obtain ⟨w, hw⟩ := hne
  rw [rootedLaw, Measure.sum_apply_of_countable] at hZ
  have h1 := tsum_eq_zero_iff.1 hZ (A, w)
  have hmem : ((A : Set Site), w) ∈ {p : Set Site × Site | ¬ ‖N p.1‖ₑ ≤ ENNReal.ofReal c} := by
    simp only [Set.mem_ofPred_eq, not_le]
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hA)).2 hA
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hmem, mul_one] at h1
  rw [measure_cluster_eq_and_mem, Set.indicator_of_mem (by exact_mod_cast hw)] at h1
  rcases ENNReal.div_eq_zero_iff.1 h1 with h | h
  · exact h
  · exact absurd h (susceptibility_lt_top hβ).ne

/-- A bad finite set is almost surely not a cluster off a finite deleted set. -/
theorem measure_mem_clustersOff_bad (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : UnitAddTorus (Fin 6)} (N : Set Site → ℂ) (hcov : IsCovariant θ N) {c : ℝ} (hc : 0 ≤ c)
    (hbd : eLpNorm (fun p : Set Site × Site => N p.1) ⊤ (rootedLaw L β) ≤ ENNReal.ofReal c)
    (U B : Finset Site) (hB : c < ‖N (B : Set Site)‖) :
    percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff U ω} = 0 := by
  by_contra hne
  have h := volumeBiased_translationClass_ne_zero_of_clustersOff hβ
    (U, (B : Set Site), (B : Set Site)) hne
  apply h
  rw [volumeBiased_eq_tsum hβ]
  refine ENNReal.div_eq_zero_iff.2 (Or.inl (tsum_eq_zero_iff.2 fun A => ?_))
  by_cases hA : (A : Set Site) ∈ translationClass (B : Set Site)
  · obtain ⟨x, hx⟩ := hA
    have hA' : c < ‖N (A : Set Site)‖ := by
      rw [← hx, hcov _ B.finite_toSet x, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
      exact hB
    rw [measure_cluster_eq_zero_of_bad hβ N hc hbd A hA', zero_mul]
  · rw [Set.indicator_of_notMem hA]
    simp

theorem ae_clustersOff_good (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : UnitAddTorus (Fin 6)} (N : Set Site → ℂ) (hcov : IsCovariant θ N) {c : ℝ} (hc : 0 ≤ c)
    (hbd : eLpNorm (fun p : Set Site × Site => N p.1) ⊤ (rootedLaw L β) ≤ ENNReal.ofReal c)
    (U : Finset Site) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ C ∈ clustersOff U ω, C.Finite → ‖N C‖ ≤ c := by
  have h : ∀ B : Finset Site, ∀ᵐ ω ∂percolationMeasure L β,
      c < ‖N (B : Set Site)‖ → (B : Set Site) ∉ clustersOff U ω := by
    intro B
    by_cases hB : c < ‖N (B : Set Site)‖
    · have h0 := measure_mem_clustersOff_bad hβ N hcov hc hbd U B hB
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' hB
  filter_upwards [ae_all_iff.2 h] with ω hω C hC hfin
  by_contra hbad
  rw [not_le] at hbad
  have := hω hfin.toFinset (by rwa [Set.Finite.coe_toFinset])
  rw [Set.Finite.coe_toFinset] at this
  exact this hC

theorem ae_cluster_good (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (N : Set Site → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hbd : eLpNorm (fun p : Set Site × Site => N p.1) ⊤ (rootedLaw L β) ≤ ENNReal.ofReal c) :
    ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite ∧ ‖N (cluster ω 0)‖ ≤ c := by
  have h : ∀ B : Finset Site, ∀ᵐ ω ∂percolationMeasure L β,
      c < ‖N (B : Set Site)‖ → cluster ω 0 ≠ (B : Set Site) := by
    intro B
    by_cases hB : c < ‖N (B : Set Site)‖
    · have h0 := measure_cluster_eq_zero_of_bad hβ N hc hbd B hB
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' hB
  filter_upwards [ae_all_iff.2 h, ae_encard_cluster_ne_top hβ] with ω hω hfin
  have hfin' : (cluster ω 0).Finite := by
    by_contra hinf
    apply hfin
    rw [Set.Infinite.encard_eq hinf]
    rfl
  refine ⟨hfin', ?_⟩
  by_contra hbad
  rw [not_le] at hbad
  have := hω hfin'.toFinset (by rwa [Set.Finite.coe_toFinset])
  rw [Set.Finite.coe_toFinset] at this
  exact this rfl

/-- The truncation of a mark to its finite sets of norm at most `c`. -/
noncomputable def trunc (c : ℝ) (N : Set Site → ℂ) : Set Site → ℂ :=
  fun A => if A.Finite ∧ ‖N A‖ ≤ c then N A else 0

theorem trunc_eq_of_good {c : ℝ} {N : Set Site → ℂ} {A : Set Site} (hA : A.Finite)
    (h : ‖N A‖ ≤ c) : trunc c N A = N A := by
  have hcond : A.Finite ∧ ‖N A‖ ≤ c := ⟨hA, h⟩
  simp only [trunc, hcond, and_self, ↓reduceIte]

theorem norm_trunc_le {c : ℝ} (hc : 0 ≤ c) (N : Set Site → ℂ) (A : Set Site) :
    ‖trunc c N A‖ ≤ c := by
  by_cases h : A.Finite ∧ ‖N A‖ ≤ c
  · simp only [trunc, h]
    exact h.2
  · simp only [trunc, h, ↓reduceIte, norm_zero]
    exact hc

theorem trunc_covariant {θ : UnitAddTorus (Fin 6)} (N : Set Site → ℂ) (hcov : IsCovariant θ N)
    (c : ℝ) (x : Site) (A : Set Site) :
    trunc c N ((· + x) '' A) = mFourier x θ * trunc c N A := by
  have himg : (· + x) '' A = x +ᵥ A := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, add_comm _ _⟩
  by_cases hA : A.Finite
  · have hfin : ((· + x) '' A).Finite := hA.image _
    have h1 : N ((· + x) '' A) = mFourier x θ * N A := by
      rw [himg]; exact hcov A hA x
    have h2 : ‖N ((· + x) '' A)‖ = ‖N A‖ := by
      rw [h1, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
    by_cases hc : ‖N A‖ ≤ c
    · have c1 : (((· + x) '' A).Finite ∧ ‖N ((· + x) '' A)‖ ≤ c) := ⟨hfin, h2 ▸ hc⟩
      have c2 : (A.Finite ∧ ‖N A‖ ≤ c) := ⟨hA, hc⟩
      simp only [trunc, c1, c2]
      exact h1
    · have c1 : ¬ (((· + x) '' A).Finite ∧ ‖N ((· + x) '' A)‖ ≤ c) := fun h => hc (h2 ▸ h.2)
      have c2 : ¬ (A.Finite ∧ ‖N A‖ ≤ c) := fun h => hc h.2
      simp only [trunc, c1, c2, ↓reduceIte, mul_zero]
  · have hfin : ¬ ((· + x) '' A).Finite := fun h =>
      hA (h.of_finite_image (add_left_injective x).injOn)
    have c1 : ¬ (((· + x) '' A).Finite ∧ ‖N ((· + x) '' A)‖ ≤ c) := fun h => hfin h.1
    have c2 : ¬ (A.Finite ∧ ‖N A‖ ≤ c) := fun h => hA h.1
    simp only [trunc, c1, c2, ↓reduceIte, mul_zero]

theorem contactOperator_trunc (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : UnitAddTorus (Fin 6)} (N : Set Site → ℂ) (hcov : IsCovariant θ N) {c : ℝ} (hc : 0 ≤ c)
    (hbd : eLpNorm (fun p : Set Site × Site => N p.1) ⊤ (rootedLaw L β) ≤ ENNReal.ofReal c) :
    contactOperator L β (trunc c N) = contactOperator L β N := by
  funext K
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, (A : Set Site) = K := ⟨hK.toFinset, hK.coe_toFinset⟩
    simp only [contactOperator, finLift_coe]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_clustersOff_good hβ N hcov hc hbd A] with ω hω
    refine tsum_congr fun C => ?_
    by_cases hCf : (C : Set Site).Finite
    · have hcond : (C : Set Site).Finite ∧ ‖N C‖ ≤ c := ⟨hCf, hω C C.2 hCf⟩
      have : trunc c N C = N C := by
        simp only [trunc, hcond, and_self, ↓reduceIte]
      rw [this]
    · have h0 : (((C : Set Site).encard : ℝ≥0∞).toReal : ℂ) = 0 := by
        rw [Set.Infinite.encard_eq hCf]
        simp
      rw [h0]
      simp
  · simp only [contactOperator, finLift, hK, dite_false]

/-! ### Covariance of the contact operator -/

theorem mem_clustersOff_image (A : Finset Site) (ω : Bond → Bool) (x : Site) {C : Set Site}
    (hC : C ∈ clustersOff A ω) :
    (· + x) '' C ∈ clustersOff (A.image (· + x)) (shiftConfig x ω) := by
  obtain ⟨y, hy, rfl⟩ := hC
  refine ⟨y + x, fun h => hy ?_, ?_⟩
  · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 h
    exact add_right_cancel hbx ▸ hb
  · rw [Auxiliary276.closeAt_shiftConfig, cluster_shiftConfig]

theorem exists_mem_clustersOff_image (A : Finset Site) (ω : Bond → Bool) (x : Site) {D : Set Site}
    (hD : D ∈ clustersOff (A.image (· + x)) (shiftConfig x ω)) :
    ∃ C ∈ clustersOff A ω, (· + x) '' C = D := by
  obtain ⟨y', hy', rfl⟩ := hD
  have hy : y' - x ∉ A := fun h => hy' (Finset.mem_image.2 ⟨y' - x, h, sub_add_cancel y' x⟩)
  refine ⟨cluster (closeAt A ω) (y' - x), ⟨y' - x, hy, rfl⟩, ?_⟩
  rw [Auxiliary276.closeAt_shiftConfig]
  conv_rhs => rw [← sub_add_cancel y' x]
  rw [cluster_shiftConfig]

/-- Translating the deleted set and the configuration translates the clusters off it. -/
noncomputable def clustersOffShift (A : Finset Site) (ω : Bond → Bool) (x : Site) :
    clustersOff A ω ≃ clustersOff (A.image (· + x)) (shiftConfig x ω) :=
  Equiv.ofBijective (fun C => ⟨(· + x) '' (C : Set Site), mem_clustersOff_image A ω x C.2⟩)
    ⟨fun C C' h => Subtype.ext
        ((Set.image_injective.2 (add_left_injective x)) (congrArg Subtype.val h)),
      fun D => by
        obtain ⟨C, hC, hCD⟩ := exists_mem_clustersOff_image A ω x D.2
        exact ⟨⟨C, hC⟩, Subtype.ext hCD⟩⟩

theorem contactOperator_covariant {θ : UnitAddTorus (Fin 6)} (f : Set Site → ℂ)
    (hf : ∀ (x : Site) (A : Set Site), f ((· + x) '' A) = mFourier x θ * f A)
    (x : Site) (K : Set Site) :
    contactOperator L β f ((· + x) '' K) = mFourier x θ * contactOperator L β f K := by
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, (A : Set Site) = K := ⟨hK.toFinset, hK.coe_toFinset⟩
    have himg : (· + x) '' (A : Set Site) = ((A.image (· + x) : Finset Site) : Set Site) := by
      rw [Finset.coe_image]
    rw [himg]
    simp only [contactOperator, finLift_coe]
    rw [Finset.card_image_of_injective _ (add_left_injective x)]
    have key : ∫ ω, ∑' C : clustersOff (A.image (· + x)) ω,
          (((C : Set Site).encard : ℝ≥0∞).toReal : ℂ) *
            ((mergeRate L ((A.image (· + x) : Finset Site) : Set Site) C).toReal : ℂ) * f C
          ∂percolationMeasure L β =
        mFourier x θ * ∫ ω, ∑' C : clustersOff A ω,
          (((C : Set Site).encard : ℝ≥0∞).toReal : ℂ) *
            ((mergeRate L (A : Set Site) C).toReal : ℂ) * f C ∂percolationMeasure L β := by
      rw [← integral_const_mul,
        ← (measurePreserving_shiftConfig L β x).integral_comp
          (shiftConfig x).measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only
      rw [← (clustersOffShift A ω x).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun C => ?_
      have hC : ((clustersOffShift A ω x C : clustersOff _ _) : Set Site) =
          (· + x) '' (C : Set Site) := rfl
      rw [hC, Finset.coe_image, Auxiliary45.mergeRate_shift, hf,
        (add_left_injective x).encard_image]
      ring
    rw [key]
    ring
  · have hK' : ¬ ((· + x) '' K).Finite := fun h =>
      hK (h.of_finite_image (add_left_injective x).injOn)
    simp only [contactOperator, finLift, hK, hK', dite_false, mul_zero]

end Auxiliary1020
end Z6

end
