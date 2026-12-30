module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Proofs.MarkedTransformMergerEquationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TreeGraphBounds

/-!
# Complex root scores off a finite set

Translate the closed configuration to put the root at zero. The subcritical envelope gives
summability even before restricting the merger sum to the undeleted clusters. This allows the two
real derivatives to be combined.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary922

open Auxiliary2965 (Site Config size measurable_size)
open Auxiliary852.MarkedTransform

private theorem integrable_score {L p : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {K : ℝ} {F : Set Site → ℂ}
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p)
    (U : Finset Site) (x : Site) :
    Integrable (fun ω => F (cluster (closeAt U ω) x)) (percolationMeasure L β) := by
  classical
  have hm : AEStronglyMeasurable (fun ω => F (cluster (closeAt U ω) x))
      (percolationMeasure L β) := by
    have h := Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if A.Finite ∧ B.Finite then F A else 0)
      (fun A B ha => by simp [ha]) (fun A B hb => by simp [hb]) x x
    apply (h.comp (measurable_closeAt U)).aestronglyMeasurable.congr
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    have hfin := (hf x).subset (cluster_mono (Auxiliary13.closeAt_le U ω) x)
    simp only [Function.comp_apply, hfin, and_self, ↓reduceIte]
  have hi : (∫⁻ ω, size (cluster (closeAt U ω) x) ^ p ∂percolationMeasure L β) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun ω => size (cluster ω x) ^ p)
      fun ω => pow_le_pow_left' (ENat.toENNReal_le.mpr (Set.encard_le_encard
        (cluster_mono (Auxiliary13.closeAt_le U ω) x))) p) ?_
    rw [Auxiliary818.lintegral_size_pow]
    exact volumeMoment_lt_top hβ p
  have hI := integrable_toReal_of_lintegral_ne_top
    (((measurable_size x).comp (measurable_closeAt U)).pow_const p).aemeasurable hi.ne
  refine (hI.const_mul K).mono' hm ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
  rw [ENNReal.toReal_pow]
  exact hF _ ((hf x).subset (cluster_mono (Auxiliary13.closeAt_le U ω) x)) ⟨x, mem_cluster_self _ _⟩

private theorem integral_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ = ((∫ ω, (f ω).re ∂μ : ℝ) : ℂ) + Complex.I * ((∫ ω, (f ω).im ∂μ : ℝ) : ℂ) := by
  have hre : Integrable (fun ω => ((f ω).re : ℂ)) μ := (Complex.reCLM.integrable_comp hf).ofReal
  have him : Integrable (fun ω => ((f ω).im : ℂ)) μ := (Complex.imCLM.integrable_comp hf).ofReal
  calc ∫ ω, f ω ∂μ = ∫ ω, (((f ω).re : ℂ) + Complex.I * ((f ω).im : ℂ)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω => by
          apply Complex.ext <;> simp)
    _ = _ := by
        rw [integral_add hre (him.const_mul Complex.I), integral_const_mul,
          integral_complex_ofReal, integral_complex_ofReal]

private theorem ae_shift_envelope {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (z : Site) :
    ∀ᵐ ω ∂percolationMeasure L β,
      (∑' a : Site, ∑' b : Site, 2 * Auxiliary818.env L p (shiftConfig z (closeAt U ω)) a b) ≠ ⊤ := by
  have hm : Measurable fun ω => ∑' a : Site, ∑' b : Site, 2 * Auxiliary818.env L p ω a b :=
    Measurable.tsum fun a => Measurable.tsum fun b =>
      measurable_const.mul (Auxiliary818.measurable_env L p a b)
  filter_upwards [(measurePreserving_shiftConfig L β z).quasiMeasurePreserving.ae
    (ae_lt_top hm (lintegral_envelope_lt_top p hL hβ).ne)] with ω hω
  have hle : shiftConfig z (closeAt U ω) ≤ shiftConfig z ω := by
    intro e
    obtain ⟨e', rfl⟩ := (bondTranslate z).surjective e
    rw [shiftConfig_apply_bondTranslate, shiftConfig_apply_bondTranslate]
    exact Auxiliary13.closeAt_le U ω e'
  exact ne_top_of_le_ne_top hω.ne (tsum_le_tsum fun a => tsum_le_tsum fun b =>
    mul_le_mul_right (Auxiliary818.env_mono L p a b hle) 2)

-- The translated undeleted clusters embed in the full cluster family. Restriction
-- along this injection preserves summability without any cancellation at deleted sites.
private theorem ae_summable {L p : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {K : ℝ} {F : Set Site → ℝ}
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p)
    (U : Finset Site) (x : Site) :
    ∀ᵐ ω ∂percolationMeasure L β,
      Summable (fun B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x} =>
        (mergeRate L (cluster (closeAt U ω) x) B).toReal *
          (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))) := by
  classical
  let c := max K 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let G (A : Set Site) := if A.Finite ∧ A.Nonempty then F ((· + x) '' A) / c else 0
  have hG (A : Set Site) : ‖G A‖ ≤ (size A).toReal ^ p := by
    unfold G
    split_ifs with h
    · rw [norm_div, Real.norm_of_nonneg hc.le, div_le_iff₀ hc, mul_comm]
      have h' := hF _ (h.1.image (· + x)) (h.2.image (· + x))
      rw [size, (add_left_injective x).encard_image] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [norm_zero]
      positivity
  let e := (Equiv.addRight (-x)).setCongr
  have he (A : Set Site) (hf : A.Finite) (hn : A.Nonempty) : c * G (e A) = F A := by
    change c * G ((· + -x) '' A) = F A
    simp only [G, hf.image, hn.image, and_self, ↓reduceIte, Set.image_image,
      neg_add_cancel_right, Set.image_id', mul_div_cancel₀ _ hc.ne']
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_shift_envelope p hL hβ U (-x)] with ω hf hE
  let η := closeAt U ω
  let ξ := shiftConfig (-x) η
  have hfin (y : Site) : (cluster η y).Finite :=
    (hf y).subset (cluster_mono (Auxiliary13.closeAt_le U ω) y)
  have hξ (y : Site) : (cluster ξ y).Finite := by
    have h := cluster_shiftConfig (-x) η (y + x)
    rw [add_neg_cancel_right] at h
    exact h.symm ▸ (hfin (y + x)).image (· + -x)
  let A := cluster η x
  have hA : cluster ξ 0 = e A := by
    have h := cluster_shiftConfig (-x) η x
    rw [add_neg_cancel] at h
    exact h
  let j : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ A} →
      {B : Set Site // B ∈ clusters ξ ∧ B ≠ cluster ξ 0} := fun B =>
    ⟨e B.1, by
      obtain ⟨y, _, hy⟩ := B.2.1
      exact ⟨y + -x, by rw [hy]; exact cluster_shiftConfig (-x) η y⟩,
      by rw [hA]; exact e.injective.ne B.2.2⟩
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  have hs := (flux_row_eq L p hG ξ hξ hE).1.comp_injective hj
  refine (hs.mul_left c).congr fun B => ?_
  change c * ((mergeRate L (cluster ξ 0) (e B.1)).toReal *
    (G (cluster ξ 0 ∪ e B.1) - G (cluster ξ 0))) = (mergeRate L A B.1).toReal * (F (A ∪ B.1) - F A)
  have hB : B.1.Finite := by
    obtain ⟨y, _, hy⟩ := B.2.1
    rw [hy]
    exact hfin y
  have hn : A.Nonempty := ⟨x, mem_cluster_self _ _⟩
  have hu : e A ∪ e B.1 = e (A ∪ B.1) := (Set.image_union (· + -x) A B.1).symm
  rw [hA, hu, show mergeRate L (e A) (e B.1) = mergeRate L A B.1 from
    Auxiliary45.mergeRate_shift L A B.1 (-x), mul_left_comm, mul_sub,
    he _ ((hfin x).union hB) (hn.mono subset_union_left), he _ (hfin x) hn]

private theorem integral_flux_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Ω → Type*} {u v : ∀ ω, ι ω → ℝ} {w : ∀ ω, ι ω → ℂ}
    (su : ∀ᵐ ω ∂μ, Summable (u ω)) (sv : ∀ᵐ ω ∂μ, Summable (v ω))
    (hu : Integrable (fun ω => ∑' i, u ω i) μ)
    (hv : Integrable (fun ω => ∑' i, v ω i) μ)
    (hw : ∀ ω i, w ω i = (u ω i : ℂ) + Complex.I * (v ω i : ℂ)) :
    (∫ ω, ∑' i, w ω i ∂μ) = ((∫ ω, ∑' i, u ω i ∂μ : ℝ) : ℂ) +
      Complex.I * ((∫ ω, ∑' i, v ω i ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul]
  refine (integral_congr_ae ?_).trans (integral_add hu.ofReal (hv.ofReal.const_mul Complex.I))
  filter_upwards [su, sv] with ω h₁ h₂
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_left,
    ← Summable.tsum_add (Complex.summable_ofReal.mpr h₁)
      ((Complex.summable_ofReal.mpr h₂).mul_left Complex.I)]
  exact tsum_congr (hw ω)

end Auxiliary922

namespace Common.RootScore

open Auxiliary922
open Auxiliary2965 (Site size)

set_option linter.unusedVariables false in
/-- Differentiate a complex score off a finite set by its real and imaginary parts. -/
theorem rootScoreOffComplex_hasDerivWithinAt_of_inputs
    (h_rootScoreOff_hasDerivWithinAt :
      ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
        (F : Set (Fin 6 → ℤ) → ℝ) (K : ℝ)
        (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
          ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
        (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
        (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        HasDerivWithinAt
          (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
          (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
              (mergeRate L (cluster (closeAt U ω) x) B).toReal *
                (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
            ∂percolationMeasure L β)
          (Set.Ici 0) (β : ℝ))
    (h_rootScoreOff_flux_bound_continuous_integral :
      ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
        (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L),
        ∃ C : ℝ, ∀ (K : ℝ) (F : Set (Fin 6 → ℤ) → ℝ),
          (∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
            ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p) →
        ∀ (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ), x ∉ U →
          let score := fun t : ℝ =>
            ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal
          let flux := fun t : ℝ =>
            ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
                (mergeRate L (cluster (closeAt U ω) x) B).toReal *
                  (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
              ∂percolationMeasure L t.toNNReal
          (∀ t ∈ Set.Icc (0 : ℝ) b, ‖flux t‖ ≤ C * K) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) b, Integrable (fun ω =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
                (mergeRate L (cluster (closeAt U ω) x) B).toReal *
                  (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x)))
              (percolationMeasure L t.toNNReal)) ∧
          ContinuousOn flux (Set.Icc 0 (b : ℝ)) ∧
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, flux u) = score t - score s)
    {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {F : Set (Fin 6 → ℤ) → ℂ} (K : ℝ)
    (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
          ((mergeRate L (cluster (closeAt U ω) x) B).toReal : ℂ) *
            (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
        ∂percolationMeasure L β)
      (Set.Ici 0) (β : ℝ) := by
  have hFre : ∀ A : Set Site, A.Finite → A.Nonempty →
      ‖(F A).re‖ ≤ K * (size A).toReal ^ p :=
    fun A hf hn => (Complex.abs_re_le_norm _).trans (hF A hf hn)
  have hFim : ∀ A : Set Site, A.Finite → A.Nonempty →
      ‖(F A).im‖ ≤ K * (size A).toReal ^ p :=
    fun A hf hn => (Complex.abs_im_le_norm _).trans (hF A hf hn)
  have hre := h_rootScoreOff_hasDerivWithinAt L hL p hp (fun A => (F A).re) K hFre U x hx β hβ
  have him := h_rootScoreOff_hasDerivWithinAt L hL p hp (fun A => (F A).im) K hFim U x hx β hβ
  have hc := hre.ofReal_comp.add (him.ofReal_comp.const_mul Complex.I)
  obtain ⟨_, hi⟩ := h_rootScoreOff_flux_bound_continuous_integral L hL p hp β hβ
  have hIre := (hi K (fun A => (F A).re) hFre U x hx).2.1 β ⟨β.coe_nonneg, le_rfl⟩
  have hIim := (hi K (fun A => (F A).im) hFim U x hx).2.1 β ⟨β.coe_nonneg, le_rfl⟩
  rw [show (β : ℝ).toNNReal = β by simp] at hIre hIim
  have sre := ae_summable hL hβ (F := fun A => (F A).re) hFre U x
  have sim := ae_summable hL hβ (F := fun A => (F A).im) hFim U x
  have hflux := integral_flux_split
    (ι := fun ω => {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x})
    sre sim hIre hIim
    (w := fun ω B => ((mergeRate L (cluster (closeAt U ω) x) B).toReal : ℂ) *
      (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x)))
    (fun _ _ => by apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im])
  rw [hflux]
  refine hc.congr_of_eventuallyEq ?_ ?_
  · have hnear : ∀ᶠ t in 𝓝[Set.Ici 0] (β : ℝ), ENNReal.ofReal t < criticalIntensity L :=
      nhdsWithin_le_nhds ((ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually
        (gt_mem_nhds (by simpa using hβ)))
    filter_upwards [hnear] with t ht
    exact integral_split (integrable_score (β := t.toNNReal) ht hF U x)
  · exact integral_split (integrable_score (β := (β : ℝ).toNNReal) (by simpa using hβ) hF U x)

end Common.RootScore
end Z6
