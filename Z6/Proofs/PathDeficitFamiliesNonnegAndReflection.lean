module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
import Z6.Proofs.PathDeficitFamiliesNonnegAndReflectionAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.FlowVariables

/-!
# Positivity and reflection for the deficit path families

The displacement mass has a finite second moment, so the characteristic function is twice
continuously differentiable and the negative Laplacian at zero is nonnegative.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary554

variable {L n : ℕ} {β : ℝ≥0} [NeZero n]

/-! ### Second moments and the sign of the Laplacian -/

private theorem regularity {f : Site → ℝ≥0∞} {g : Wave → ℂ} (hc : cost f < ⊤)
    (he : ∀ k, g k = ∑' d, (f d).toReal * F16.latticePhase k d) :
    ContDiff ℝ 2 g ∧ 0 ≤ (g 0).re ∧ 0 ≤ -(Laplacian.laplacian g 0).re := by
  let μ : Measure Wave := Measure.sum fun d => f d • Measure.dirac (latticeEuclid d)
  have hm : μ univ < ⊤ := by
    simpa only [μ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one] using total_finite hc
  let : IsFiniteMeasure μ := ⟨hm⟩
  have hg : g = charFun μ := by
    funext k
    rw [he, charFun_apply]
    unfold μ
    rw [integral_sum_measure]
    · refine tsum_congr fun d => ?_
      rw [integral_smul_measure, integral_dirac, Complex.real_smul, real_inner_comm,
        F16.latticePhase, mul_comm Complex.I]
    · refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      simp
  have hp : MemLp id (2 : ℕ) μ := by
    apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
    refine ⟨by fun_prop, ?_⟩
    change (∫⁻ x : Wave, ‖‖x‖ ^ 2‖ₑ ∂μ) < ⊤
    simp only [μ, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
      ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact lt_of_le_of_lt (tsum_le_tsum fun d => mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _) hc
  rw [hg, charFun_zero, Complex.ofReal_re]
  refine ⟨contDiff_charFun hp, ENNReal.toReal_nonneg, ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 6) ℝ)]
  have h (i : Fin 6) : iteratedFDeriv ℝ 2 (charFun μ) 0
      ![EuclideanSpace.basisFun (Fin 6) ℝ i, EuclideanSpace.basisFun (Fin 6) ℝ i] =
      -((∫ x, (x i) ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [iteratedFDeriv_charFun hp, Complex.I_sq, neg_one_mul, ← integral_complex_ofReal]
    simp [Fin.prod_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, sq]
  simp only [h, Complex.re_sum, Complex.neg_re, Complex.ofReal_re,
    Finset.sum_neg_distrib, neg_neg]
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem real_nonneg (L : ℕ) (β : ℝ≥0) (f : Tuple n → ℝ) (hf : ∀ A, 0 ≤ f A) :
    0 ≤ rootBracketReal L β (F16.pathSum L n f) := by
  refine integral_nonneg fun ω => div_nonneg ?_ ENNReal.toReal_nonneg
  unfold F16.pathSum finLift
  split
  · exact tsum_nonneg fun A => mul_nonneg ENNReal.toReal_nonneg (hf A.val)
  · exact le_rfl

private theorem end_nonneg (h : ∀ U (p q : ℕ+) u v, 0 ≤ offDeficit L β U p q u v)
    (A B U : Finset Site) (p q : ℕ+) : 0 ≤ pathEndDeficit L β A B U p q :=
  tsum_nonneg fun u => tsum_nonneg fun v =>
    mul_nonneg (mul_nonneg (att_nn _ _ _) (att_nn _ _ _)) (h U p q u v)

end Auxiliary554

open Auxiliary554

set_option linter.unusedVariables false in
/-- The spatial measure is represented by its masses at lattice displacements. The normalized
conclusions apply at positive intensity, where the source units are positive. -/
theorem path_deficit_families_nonneg_and_reflection_of_inputs
    (h_exterior_deficits_nonneg_and_domain_order : ∀
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (hUU' : U ⊆ U'),
    let μ := percolationMeasure L β
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
      let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
      offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
      0 ≤ offDeficit L β U' p q u v ∧
      offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
      offDeficit L β U p q u v ≤ common.toReal) ∧
    ∀ u z v y : Fin 6 → ℤ,
      0 ≤ vertexDeficit L β U' u z v y ∧
      vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
      vertexDeficit L β U u z v y ≤
        (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
          y ∈ clusterOff U ω u}).toReal)
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let mass (d : Fin 6 → ℤ) := rootBracket L β fun ω K =>
      ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
          (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω K},
        pathWeight L A.val *
          ∑' u : Fin 6 → ℤ, ∑' v : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ,
            ENNReal.ofReal (attachWeight L (A.val 0) u * attachWeight L (A.val (Fin.rev 0)) v *
              vertexDeficit L β (pathUnion A.val) u z v (z + d))
    (∑' d, mass d * ENNReal.ofReal (1 + ‖latticeEuclid d‖ ^ 2)) < ⊤ ∧
    (∀ d e, mass (Function.update d e (-d e)) = mass d) ∧
    (∀ k, phasedPathDeficit L β n k = ∑' d, (mass d).toReal * F16.latticePhase k d) ∧
    ContDiff ℝ 2 (phasedPathDeficit L β n) ∧
    0 ≤ pathDeficit L β n ∧ 0 ≤ secondMomentPathDeficit L β n ∧
    (∀ i, 0 ≤ markedPathDeficit L β n i) ∧
    (0 < β → 0 < cycleUnitU L β (n + 1) ∧ 0 < zetaReal L β ∧ 0 < xiSqReal L β ∧
      0 ≤ normalizedPathDeficit L β n ∧ 0 ≤ normalizedSecondMomentPathDeficit L β n ∧
      0 ≤ spatialPathDeficitCoeff L β n ∧ ∀ i, 0 ≤ normalizedMarkedPathDeficit L β n i) := by
  intro m
  have hm : m = Auxiliary554.mass L β n := funext (mass_eq L β n)
  rw [hm]
  -- Use the input on the same deleted domain for the common-cluster bound
  -- and the two nonnegativity statements.
  have h := fun U => h_exterior_deficits_nonneg_and_domain_order L β hβ U U (Finset.Subset.refl U)
  have hu : Upper L β := fun U u z v y => ((h U).2 u z v y).2.2
  have hn := fun U u z v y => ((h U).2 u z v y).1
  have ho := fun U p q u v => ((h U).1 p q u v).2.2.2.1
  have hc := cost_finite hL hβ hu n
  have he := fourier hβ hn (total_finite hc)
  obtain ⟨hd, h₀, hΔ⟩ := regularity hc he
  have hP : 0 ≤ pathDeficit L β n := h₀
  have hK : 0 ≤ secondMomentPathDeficit L β n :=
    real_nonneg L β _ fun _ => end_nonneg ho _ _ _ _ _
  have hA (i : Fin n) : 0 ≤ markedPathDeficit L β n i :=
    real_nonneg L β _ fun _ => mul_nonneg (Nat.cast_nonneg _) (end_nonneg ho _ _ _ _ _)
  refine ⟨hc, reflect_mass L β n, he, hd, hP, hK, hA, fun hpos => ?_⟩
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hp : 0 < (β : ℝ) := hpos
  have hχ := chiReal_pos hb
  have hG := Auxiliary243.flowG_pos hL hβ
  have hlam := flowLambda_pos hL hp hb
  have hU : 0 < cycleUnitU L β (n + 1) := by unfold cycleUnitU; positivity
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb)
  have hξ : 0 < xiSqReal L β := by
    have hs := flowS_pos hL hp hb
    exact (div_pos_iff_of_pos_right hχ).mp hs
  exact ⟨hU, hζ, hξ, div_nonneg hP hU.le, div_nonneg hK (mul_pos hU hζ).le,
    div_nonneg hΔ (mul_pos hU hξ).le, fun i => div_nonneg (hA i) (mul_pos hU hζ).le⟩

end Z6
