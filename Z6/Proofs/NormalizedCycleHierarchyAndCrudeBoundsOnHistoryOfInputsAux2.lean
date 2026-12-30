module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.Proofs.FixedRankSpatialCycleLawsOnHistoryV2OfInputsAux
import all Z6.Proofs.FixedRankSpatialCycleCrudeBound
import Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.MarkedCycleExactMergerExpansion

/-!
# Crude spatial cycle bound at a point of a coarse history

The scalar majorant of the phased sum is interpolated with its high directional derivative bound,
as in the stopped proof; both inputs are pointwise here.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2751
noncomputable section
open Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

/-- A two-mark scalar bound of order `j^(-a)` gives a spatial bound of order `j^(-2a)`. -/
theorem spatial_crude (r : ℕ) [NeZero r] (hr : 2 ≤ r) {a : ℝ} (ha : 0 < a)
    (M c₀ A : ℝ) (hc₀ : 0 < c₀) (hA : 0 < A) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      c₀ ≤ flowG L β → flowB L β ≤ M → 0 < j → j ≤ 1 →
      c₀ * j ≤ flowLambda L β → flowLambda L β ≤ 1 →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k ∧
        twoPointMoment L β (2*k) + sigmaMoment L β (2*k) ≤ Cmom k * corrLength L β ^ (2*k)) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      ∀ i : Fin r, i ≠ 0 →
        |normalizedCycleSum L β r (markVector [0, i])| ≤ A * j ^ (-a) →
        |spatialCycleCoeff L β r i| ≤ C * j ^ (-(2 * a)) := by
  obtain ⟨m, hm, hma⟩ := Auxiliary371.pick_order ha
  obtain ⟨B, hB, HD⟩ := aux16_pointwise_derivatives (2*m) r M c₀ hc₀ Cmom Cpiv
  obtain ⟨Cint, hCore⟩ := Auxiliary861.core_curvature hm
  let t : ℝ := 1 / (m : ℝ)
  let B' : ℝ := B * c₀ ^ (-2 : ℝ)
  have hB' : 0 < B' := by positivity
  let C : ℝ := 6 * |Cint| * (A + A ^ (1 - t) * B' ^ t) + 1
  have hC : 0 < C := by positivity
  refine ⟨max (max 3 (r*4+2)) (2*(2*m)+1), C, hC, ?_⟩
  intro L β j hL hb hβ hG hBM hj hj1 hl hl1 hsupp hmom hpiv i hi hc2
  have hJ1 : max 3 (r*4+2) ≤ max (max 3 (r*4+2)) (2*(2*m)+1) := le_max_left _ _
  have hJ2 : 2*(2*m)+1 ≤ max (max 3 (r*4+2)) (2*(2*m)+1) := le_max_right _ _
  have hx : 0 < (β : ℝ) := by linarith
  have hlam : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hl
  have hD := HD hL hb hβ hG hBM hlam hl1 hsupp
    (fun k hk hk' => (hmom k hk (hk'.trans hJ1)).1)
    (hpiv (r*4) (by omega) (by omega))
    (hmom _ (by omega) hJ2).2 r hr le_rfl i hi
  have hbc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hbc
  have hG0 : 0 < flowG L β := hc₀.trans_le hG
  have hξ := Auxiliary92.corrLength_pos hL hx hb
  have hxi : 0 < xiSqReal L β := by
    unfold corrLength at hξ
    exact Real.sqrt_pos.mp hξ
  have hξsq : corrLength L β ^ 2 = xiSqReal L β := Real.sq_sqrt hxi.le
  have hU : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hfin := ((marked_cycle_exact_merger_expansion L hL β hb r hr).1 i hi).1
  have hmaj (w : EuclideanSpace ℝ (Fin 6)) :
      ‖phasedCycleSum L β r i w / (cycleUnitU L β r : ℂ)‖ ≤ A * j ^ (-a) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU, div_le_iff₀ hU]
    refine (Auxiliary371.phase_majorant hfin w).trans ?_
    rw [normalizedCycleSum_two_marks, abs_div, abs_of_pos hU, div_le_iff₀ hU] at hc2
    exact (le_abs_self _).trans hc2
  have hscale (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ 1) :
      ‖(corrLength L β)⁻¹ • w‖ * corrLength L β ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hξ]
    calc (corrLength L β)⁻¹ * ‖w‖ * corrLength L β = ‖w‖ := by field_simp
      _ ≤ 1 := hw
  have hlj : flowLambda L β ^ (-2 : ℝ) ≤ c₀ ^ (-2 : ℝ) * j ^ (-2 : ℝ) := by
    rw [← Real.mul_rpow hc₀.le hj.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num)
  have hmain (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ * corrLength L β ≤ 1) :
      ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (phasedCycleSum L β r i) w ∧
        ∀ e : Fin 6, ‖iteratedDeriv (2 * m) (fun u : ℝ => phasedCycleSum L β r i
          (w + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
            B' * j ^ (-2 : ℝ) * corrLength L β ^ (2 * m) * cycleUnitU L β r := by
    have h := hD w hw
    simp only [Real.toNNReal_coe, Function.comp_def] at h
    refine ⟨h.1, fun e => ?_⟩
    refine ((le_add_of_nonneg_right (div_nonneg (norm_nonneg _)
      (mul_pos hG0 hχ).le)).trans (h.2.2 e)).trans ?_
    calc B * corrLength L β ^ (2 * m) * cycleUnitU L β r * flowLambda L β ^ (-2 : ℝ)
        ≤ B * corrLength L β ^ (2 * m) * cycleUnitU L β r *
          (c₀ ^ (-2 : ℝ) * j ^ (-2 : ℝ)) := by gcongr
      _ = _ := by unfold B'; ring
  have hmaj' : ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
      ‖phasedCycleSum L β r i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β r : ℂ) -
        ((0 : ℝ) : ℂ)‖ ≤ A * j ^ (-a) := by
    intro v _
    rw [Complex.ofReal_zero, sub_zero]
    exact hmaj _
  have hcore := hCore (phasedCycleSum L β r i) (fun _ => 0) (corrLength L β) (cycleUnitU L β r)
    (A * j ^ (-a)) (B' * j ^ (-2 : ℝ)) 0 hξ hU
    (by positivity) (by positivity) le_rfl
    (fun w hw => (hmain _ (hscale w hw)).1) (fun _ _ => contDiffAt_const)
    hmaj'
    (fun w hw e => ((hmain _ (hscale w hw)).2 e).trans (le_of_eq (by ring)))
    (fun _ _ _ => by simp)
  simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero, add_zero,
    hξsq] at hcore
  have hpow := Auxiliary371.power_bound hj hj1 hA hB' ha (show 0 ≤ t by positivity) hma
  rw [spatialCycleCoeff, neg_div, abs_neg]
  calc
    _ ≤ _ := hcore
    _ ≤ 6 * |Cint| * (A * j ^ (-a) + (A * j ^ (-a)) ^ (1 - t) *
        (B' * j ^ (-2 : ℝ)) ^ t) := by
      gcongr
      exact le_abs_self _
    _ ≤ (6 * |Cint| * (A + A ^ (1 - t) * B' ^ t)) * j ^ (-(2 * a)) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hpow (show 0 ≤ (6 : ℝ) * |Cint| by positivity)
    _ ≤ C * j ^ (-(2 * a)) := by
      gcongr
      unfold C
      linarith

end

end Z6.Auxiliary2751
