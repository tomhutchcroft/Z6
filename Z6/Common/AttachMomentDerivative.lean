module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
import Z6.Bridge.Moments
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.Rerooting
import Z6.Model.Monotonicity

/-!
# Derivative of the exterior attachment moment

The root-score derivative and the uniform bound and continuity of its flux are inputs.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary927

private abbrev Site := Fin 6 → ℤ

private theorem offMoment_toReal_eq_integral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (k : ℕ)
    (x : Site) (hx : x ∉ A) :
    (offMoment L β A k x).toReal =
      ∫ ω, (((cluster (closeAt A ω) x).encard : ℝ≥0∞).toReal) ^ k
        ∂percolationMeasure L β := by
  let f (ω : Bond → Bool) := ((cluster (closeAt A ω) x).encard : ℝ≥0∞) ^ k
  have hm : Measurable f :=
    (Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster x).comp
      (measurable_closeAt A))).pow_const k
  have hfin : (∫⁻ ω, f ω ∂percolationMeasure L β) < ⊤ := by
    simpa only [f, offMoment, clusterOff_of_notMem hx] using Auxiliary47.offMoment_lt_top hβ A k x
  simpa only [offMoment, clusterOff_of_notMem hx, f, ENNReal.toReal_pow] using
    (integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)).symm

private theorem attachMoment_toReal_eq_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (k : ℕ) :
    (attachMoment L β A k).toReal = ∑ x ∈ Auxiliary47.attachCandidatesOff L A,
      attachWeight L A x *
        ∫ ω, (((cluster (closeAt A ω) (x : Site)).encard : ℝ≥0∞).toReal) ^ k
          ∂percolationMeasure L β := by
  unfold attachMoment
  rw [tsum_eq_sum (s := Auxiliary47.attachCandidatesOff L A),
    ENNReal.toReal_sum (fun (x : {x : Site // x ∉ A}) _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Auxiliary47.offMoment_lt_top hβ A k x).ne)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A x),
      offMoment_toReal_eq_integral hβ A k x x.property]
  · intro x hx
    rw [Auxiliary47.attachWeight_zero_of_notMem_off L A x hx, ENNReal.ofReal_zero, zero_mul]

private theorem sum_attachWeight_le_card {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) :
    (∑ x ∈ Auxiliary47.attachCandidatesOff L A, attachWeight L A x) ≤ (A.card : ℝ) := by
  have htotal : (∑' x : Site, ENNReal.ofReal (attachWeight L A x)) = (A.card : ℝ≥0∞) := by
    simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
      (fun a (_ : a ∈ A) => Bridge.interaction_nonneg L _),
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      Auxiliary2965.rate_row L _ hL, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hle : (∑ x ∈ Auxiliary47.attachCandidatesOff L A, ENNReal.ofReal (attachWeight L A x)) ≤
      (A.card : ℝ≥0∞) := by
    calc
      _ ≤ ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) :=
        sum_le_tsum _
      _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun x => ENNReal.ofReal (attachWeight L A x))
      _ = _ := htotal
  have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top A.card) hle
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.toReal_natCast] at hreal
  simpa only [show ∀ x, (ENNReal.ofReal (attachWeight L A x)).toReal = attachWeight L A x from
    fun x => ENNReal.toReal_ofReal (attachWeight_nonneg L A x)] using hreal

end Auxiliary927

namespace Common.ParametricScore

-- Keep the named hypotheses in the universally quantified input statements.
set_option linter.unusedVariables false in
/-- Derivative of the exterior attachment moment `S_k(A)` at a fixed finite `A`, with a bound linear
in `|A|` uniform on `[0, b]`. -/
theorem attachMoment_hasDerivWithinAt_of_inputs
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
    {L : ℕ} (hL : 1 ≤ L) (k : ℕ) (hk : 1 ≤ k)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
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
      ContinuousOn flux (Set.Icc 0 (b : ℝ)) := by
  classical
  let F (B : Set (Fin 6 → ℤ)) := ((B.encard : ℝ≥0∞).toReal) ^ k
  have hF (B : Set (Fin 6 → ℤ)) (_ : B.Finite) (_ : B.Nonempty) :
      ‖F B‖ ≤ 1 * ((B.encard : ℝ≥0∞).toReal) ^ k := by
    have hB : 0 ≤ F B := pow_nonneg ENNReal.toReal_nonneg k
    simpa only [Real.norm_of_nonneg hB, one_mul] using (le_rfl : F B ≤ F B)
  obtain ⟨Cflux, hflux⟩ := h_rootScoreOff_flux_bound_continuous_integral L hL k hk b hb
  let C := max Cflux (volumeMoment L b k).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg.trans (le_max_right _ _)
  refine ⟨C, fun A => ?_⟩
  dsimp only
  let score (x : {x : Fin 6 → ℤ // x ∉ A}) (t : ℝ) :=
    ∫ ω, F (cluster (closeAt A ω) (x : Fin 6 → ℤ)) ∂percolationMeasure L t.toNNReal
  let rootFlux (x : {x : Fin 6 → ℤ // x ∉ A}) (t : ℝ) :=
    ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clustersOff A ω ∧ B ≠ cluster (closeAt A ω) (x : Fin 6 → ℤ)},
        (mergeRate L (cluster (closeAt A ω) (x : Fin 6 → ℤ)) B).toReal *
          (F (cluster (closeAt A ω) (x : Fin 6 → ℤ) ∪ B) -
            F (cluster (closeAt A ω) (x : Fin 6 → ℤ)))
      ∂percolationMeasure L t.toNNReal
  let S := Auxiliary47.attachCandidatesOff L A
  change (∀ β : ℝ≥0, β ≤ b →
      HasDerivWithinAt (fun t : ℝ => (attachMoment L t.toNNReal A k).toReal)
        (∑' x : {x : Fin 6 → ℤ // x ∉ A}, attachWeight L A x * rootFlux x β)
        (Set.Ici 0) (β : ℝ)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) b,
      ‖∑' x : {x : Fin 6 → ℤ // x ∉ A}, attachWeight L A x * rootFlux x t‖ ≤ C * A.card) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) b, ‖(attachMoment L t.toNNReal A k).toReal‖ ≤ C * A.card) ∧
    ContinuousOn (fun t => ∑' x : {x : Fin 6 → ℤ // x ∉ A}, attachWeight L A x * rootFlux x t)
      (Set.Icc 0 (b : ℝ))
  have hsum (t : ℝ) :
      (∑' x : {x : Fin 6 → ℤ // x ∉ A}, attachWeight L A x * rootFlux x t) =
        ∑ x ∈ S, attachWeight L A x * rootFlux x t :=
    tsum_eq_sum fun x hx => by
      rw [Auxiliary47.attachWeight_zero_of_notMem_off L A x hx, zero_mul]
  simp only [hsum]
  have hroot (x : {x : Fin 6 → ℤ // x ∉ A}) :=
    hflux 1 F hF A x x.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β hβb
    have hβ : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβb) hb
    have hd : HasDerivWithinAt
        (fun t : ℝ => ∑ x ∈ S, attachWeight L A x * score x t)
        (∑ x ∈ S, attachWeight L A x * rootFlux x β) (Set.Ici 0) (β : ℝ) := by
      refine HasDerivWithinAt.fun_sum fun x _ => ?_
      have hx : HasDerivWithinAt (score x) (rootFlux x β) (Set.Ici 0) (β : ℝ) := by
        simpa only [score, rootFlux, Real.toNNReal_coe] using
          h_rootScoreOff_hasDerivWithinAt L hL k hk F 1 hF A x x.property β hβ
      exact hx.const_mul _
    have hnear : ∀ᶠ t : ℝ in 𝓝 (β : ℝ), (t.toNNReal : ℝ≥0∞) < criticalIntensity L := by
      have hc : Continuous (fun t : ℝ => (t.toNNReal : ℝ≥0∞)) := by fun_prop
      exact (hc.tendsto _).eventually (gt_mem_nhds (by simpa using hβ))
    apply hd.congr_of_eventuallyEq_of_mem _ β.coe_nonneg
    exact (hnear.filter_mono nhdsWithin_le_nhds).mono fun t ht =>
      Auxiliary927.attachMoment_toReal_eq_sum ht A k
  · intro t ht
    calc
      _ ≤ ∑ x ∈ S, ‖attachWeight L A x * rootFlux x t‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ S, C * attachWeight L A x := by
        apply Finset.sum_le_sum
        intro x _
        have hx : ‖rootFlux x t‖ ≤ Cflux := by simpa only [mul_one] using (hroot x).1 t ht
        rw [norm_mul, Real.norm_of_nonneg (attachWeight_nonneg L A x), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (attachWeight_nonneg L A x)
      _ ≤ C * A.card := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Auxiliary927.sum_attachWeight_le_card hL A) hC
  · intro t ht
    have ht' : t.toNNReal ≤ b := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_mono ht.2
    have hmono : volumeMoment L t.toNNReal k ≤ volumeMoment L b k :=
      lintegral_cluster_mono L ht' (Bridge.measurable_coe_encard.pow_const k)
        (fun _ _ h => pow_le_pow_left' (ENat.toENNReal_le.mpr (Set.encard_le_encard h)) k)
    have hle : attachMoment L t.toNNReal A k ≤ (A.card : ℝ≥0∞) * volumeMoment L b k :=
      (Auxiliary49.attachMoment_le hL t.toNNReal A k).trans (mul_le_mul_right hmono _)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc
      _ ≤ ((A.card : ℝ≥0∞) * volumeMoment L b k).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card)
          (volumeMoment_lt_top hb k).ne) hle
      _ ≤ C * A.card := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · exact continuousOn_finsetSum _ fun x _ =>
      continuousOn_const.mul (hroot x).2.2.1

end Common.ParametricScore

end Z6

end
