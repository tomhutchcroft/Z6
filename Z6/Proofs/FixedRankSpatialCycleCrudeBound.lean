module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux2

/-!
# Crude spatial cycle bound at fixed rank

We interpolate the scalar majorant of the phased sum with its high directional derivative bound to
obtain an arbitrarily small power loss for its curvature.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary371

private lemma marks_prod {r : ℕ} (a : Fin r → ℝ≥0∞) (l : List (Fin r)) :
    ∏ j, a j ^ markVector l j = (l.map a).prod := by
  rw [Finset.prod_list_map_count]
  refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  rw [markVector, List.count_eq_zero.mpr (by simpa using hj), pow_zero]

private lemma pair_majorant (A B : Set (Fin 6 → ℤ)) (w : EuclideanSpace ℝ (Fin 6)) :
    ‖∑' x : A, ∑' y : B, Complex.exp (Complex.I *
      (inner ℝ w (latticeEuclid ((y : Fin 6 → ℤ) - x)) : ℝ))‖ₑ ≤
        (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) := by
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  rw [← ENNReal.tsum_set_const]
  refine tsum_le_tsum fun x => eNorm_tsum_le_tsum_eNorm.trans ?_
  conv_rhs => rw [← mul_one (B.encard : ℝ≥0∞), ← ENNReal.tsum_set_const]
  refine tsum_le_tsum fun y => ?_
  rw [← ofReal_norm, Complex.norm_exp]
  simp

private lemma eNorm_cast_le (a : ℝ≥0∞) : ‖(a.toReal : ℂ)‖ₑ ≤ a := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private lemma phase_majorant {L : ℕ} {β : ℝ≥0} {r : ℕ} [NeZero r] {i : Fin r}
    (hfin : cycleSum L β r (markVector [0, i]) < ⊤)
    (w : EuclideanSpace ℝ (Fin 6)) :
    ‖phasedCycleSum L β r i w‖ ≤ (cycleSum L β r (markVector [0, i])).toReal := by
  rw [← toReal_eNorm]
  apply ENNReal.toReal_mono hfin.ne
  unfold phasedCycleSum cycleSum rootBracketComplex rootBracket
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => ?_)
  rw [div_eq_mul_inv, div_eq_mul_inv, eNorm_mul, ← Complex.ofReal_inv, ← ENNReal.toReal_inv]
  refine mul_le_mul' ?_ (eNorm_cast_le _)
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => ?_)
  rw [eNorm_mul, marks_prod]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_le_mul' (eNorm_cast_le _) (pair_majorant _ _ w)

private lemma normalized_majorant {L : ℕ} {β : ℝ≥0} {r : ℕ} [NeZero r] {i : Fin r}
    (hi : i ≠ 0) (hU : 0 < cycleUnitU L β r) {ε : ℝ}
    (h : ∀ (a : Fin r → ℕ), (∑ j, a j) = 3 → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
      cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
      normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤ ε)
    (w : EuclideanSpace ℝ (Fin 6)) :
    ‖phasedCycleSum L β r i w / (cycleUnitU L β r : ℂ)‖ ≤ ε := by
  obtain ⟨hf, _, hsum⟩ := h (markVector [0, i, i]) (by rw [sum_markVector]; rfl)
    ⟨i, 0, hi, List.count_pos_iff.mpr (by simp), List.count_pos_iff.mpr (by simp)⟩
  have hz : 0 ≤ zetaReal L β := by unfold zetaReal chiReal; positivity
  have hn : 0 ≤ normalizedCycleSum L β r (markVector [0, i, i]) := by
    unfold normalizedCycleSum
    positivity
  rw [normalizedCycleSum_two_marks] at hsum
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU]
  exact (div_le_div_of_nonneg_right (phase_majorant hf w) hU.le).trans
    ((le_add_of_nonneg_right hn).trans hsum)

private lemma rate_bound {d g v u t δ : ℝ} (hd : 0 < d) (hδ : δ ≤ 1e-5)
    (hg : |g / d + 3| ≤ δ) (hv : |v / d + 6| ≤ δ)
    (ht : |t / d ^ 2 + 21 / 2| ≤ δ) (hflow : t = (2 * v - 3 * u) * d)
    (r : ℕ) :
    |(r : ℝ) * g + t / d| + |u| ≤ (4 * r + 12) * d := by
  have hdiv (x : ℝ) : |x| / d = |x / d| := by rw [abs_div, abs_of_pos hd]
  have hg' : |g| ≤ 4 * d := by
    rw [← div_le_iff₀ hd, hdiv]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hg).1, (abs_le.mp hg).2])
  have ht' : |t / d| ≤ 11 * d := by
    rw [← div_le_iff₀ hd, hdiv, show t / d / d = t / d ^ 2 by ring]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2])
  have hu : |u| ≤ d := by
    have he : u / d = (2 * (v / d) - t / d ^ 2) / 3 := by
      rw [hflow]
      field_simp
      ring
    rw [← div_le_one hd, hdiv, he]
    exact abs_le.mpr (by
      constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2, (abs_le.mp ht).1,
        (abs_le.mp ht).2])
  calc
    _ ≤ |(r : ℝ) * g| + |t / d| + |u| := by gcongr; exact abs_add_le _ _
    _ ≤ (r : ℝ) * (4 * d) + 11 * d + d := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
      gcongr
    _ = _ := by ring

private lemma pick_order {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ, 2 ≤ m ∧ 2 * (1 / (m : ℝ)) ≤ a := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 / a) 1)
  obtain ⟨h, h'⟩ := max_lt_iff.mp hm
  have hm2 : 1 < m := by exact_mod_cast h'
  refine ⟨m, hm2, ?_⟩
  rw [mul_one_div, div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm]
  exact ((div_lt_iff₀ ha).mp h).le

private lemma power_bound {d A B a t : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (ht : 0 ≤ t) (hat : 2 * t ≤ a) :
    A * d ^ (-a) + (A * d ^ (-a)) ^ (1 - t) * (B * d ^ (-2 : ℝ)) ^ t ≤
      (A + A ^ (1 - t) * B ^ t) * d ^ (-(2 * a)) := by
  rw [add_mul, Real.mul_rpow hA.le (by positivity), Real.mul_rpow hB.le (by positivity),
    ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, mul_mul_mul_comm (A ^ (1 - t)),
    ← Real.rpow_add hd]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) hA.le)
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by nlinarith [mul_nonneg ha.le ht]))
      (by positivity))

private lemma finish_bound {d s θ u a ν C D : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 2 * a ≤ ν) (ha' : 2 * a ≤ 1 / 2) (hC : 0 < C) (hD : 0 ≤ D)
    (hs : |s| ≤ C * d ^ (-(2 * a))) (ht : |θ| + |u| ≤ D * d) :
    s ≤ (C + D * C) * d ^ (-ν) ∧
      |θ * s| + |u * s| ≤ (C + D * C) * d ^ (1 / 2 : ℝ) := by
  constructor
  · refine (le_abs_self _).trans (hs.trans ?_)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (by positivity) (by positivity)
  · rw [abs_mul, abs_mul, ← add_mul]
    calc
      _ ≤ (D * d) * (C * d ^ (-(2 * a))) :=
        mul_le_mul ht hs (abs_nonneg _) (by positivity)
      _ = D * C * d ^ (1 + -(2 * a)) := by
        rw [Real.rpow_add hd, Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hC.le)
        (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (by positivity) (by positivity)

end Auxiliary371

set_option linter.unusedVariables false in
theorem fixed_rank_spatial_cycle_crude_bound_of_inputs
    (h_phased_cycle_high_derivative_moment_bounds :
      ∀ (R j : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ Cj > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let G := flowG L β
            let χ := chiReal L β
            let ξ := corrLength L β
            let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
                (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
            let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
              markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
            let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
              (2 * G * χ : ℝ) * rs w * phase β r i w +
                ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
                ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
            let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
              derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
            let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
                (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
              iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
            ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
            ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
              DifferentiableWithinAt ℝ (fun b => phase b r i w) (Ici 0) (β : ℝ) ∧
              ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
              ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
              ∀ e : Fin 6,
                ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
                  Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ))
    (h_joining_pair_moments_and_power_tails :
      ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
        (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let d := flowLambda L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := G * χ / a
            let single (F : ℝ≥0∞ → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) *
                    ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                      ENNReal.ofReal (interaction L (x.1 - u.1)) *
                        ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
                  ENNReal.ofReal (G * χ ^ 2)
            pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
            pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
            single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
            (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
              (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
                Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
                (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
              (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
                (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
              let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
                1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
              (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
                Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_fixed_rank_crude_cycle_bound :
      ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
              (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
              cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
              normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
                C * flowLambda L β ^ (-ν))
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        ∀ i : Fin r, i ≠ 0 →
          let s := spatialCycleCoeff L β r i
          s ≤ C * lam ^ (-ν) ∧
          |θ r * s| + |uRate L β * s| ≤ C * lam ^ (1 / 2 : ℝ) := by
  -- The scalar bound and directional derivatives suffice for the interpolation estimate.
  clear h_joining_pair_moments_and_power_tails
  let a : ℝ := min ν (1 / 2) / 2
  have ha : 0 < a := div_pos (lt_min hν (by norm_num)) (by norm_num)
  have haν : 2 * a ≤ ν := by dsimp [a]; linarith [min_le_left ν (1 / 2 : ℝ)]
  have haHalf : 2 * a ≤ 1 / 2 := by dsimp [a]; linarith [min_le_right ν (1 / 2 : ℝ)]
  obtain ⟨m, hm, hma⟩ := Auxiliary371.pick_order ha
  obtain ⟨A, hA, LA, hScalar⟩ := h_fixed_rank_crude_cycle_bound r inferInstance hr a ha δ M c₀ K K' hc₀ hc₀1
  obtain ⟨B, hB, LB, hHigh⟩ := h_phased_cycle_high_derivative_moment_bounds r m δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cint, hCore⟩ := Auxiliary861.core_curvature hm
  let t : ℝ := 1 / (m : ℝ)
  let C : ℝ := 6 * |Cint| * (A + A ^ (1 - t) * B ^ t) + 1
  let D : ℝ := 4 * (r : ℝ) + 12
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C + D * C, by positivity, max (max LA LB) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hist β hβ hs hT
  obtain ⟨⟨hLA, hLB⟩, hLone, hLc⟩ := (by simpa only [max_le_iff] using hL :
    (LA ≤ L ∧ LB ≤ L) ∧ 1 ≤ L ∧ ⌈c₀⁻¹⌉₊ ≤ L)
  have ⟨hlam, hlam1⟩ := Auxiliary242.lambda_le_one hLone hLc hist hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hb := (Auxiliary269.lambda_le_of_stopped hLone hist hβ hs hT).1
  have hβpos : (0 : ℝ) < β := by linarith
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary243.flowG_pos hLone hβ
  have hS := flowS_pos hLone hβpos hβ'
  have hxi : 0 < xiSqReal L β := by
    have heq : xiSqReal L β = flowS L β * chiReal L β := by
      unfold flowS
      field_simp
    rw [heq]
    positivity
  have hξ : 0 < corrLength L β := Real.sqrt_pos.2 hxi
  have hξsq : corrLength L β ^ 2 = xiSqReal L β := Real.sq_sqrt hxi.le
  have hU : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hS0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨hg, hv, hderiv, _⟩ := hist.1.2.2.2 β β.coe_nonneg hβ' hhalf hT
  have hRate := Auxiliary371.rate_bound hlam hist.1.2.1 hg hv hderiv
    (Auxiliary383.timeDeriv_lambda hLone (NNReal.coe_pos.1 hβpos) hβ) r
  dsimp only
  intro i hi
  have hscalar := hScalar L hLA T hist β hβ hs hT i
  have hhigh := hHigh L hLB T hist β hβ hs hT r hr le_rfl i hi
  have hscale (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ 1) :
      ‖(corrLength L β)⁻¹ • w‖ * corrLength L β ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hξ]
    calc (corrLength L β)⁻¹ * ‖w‖ * corrLength L β = ‖w‖ := by field_simp
      _ ≤ 1 := hw
  have hmain (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ * corrLength L β ≤ 1) :
      ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (phasedCycleSum L β r i) w ∧
        ∀ e : Fin 6, ‖iteratedDeriv (2 * m) (fun u : ℝ => phasedCycleSum L β r i
          (w + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
            B * corrLength L β ^ (2 * m) * cycleUnitU L β r * flowLambda L β ^ (-2 : ℝ) := by
    obtain ⟨_, _, hc, hd⟩ := hhigh w hw
    refine ⟨by simpa only [Real.toNNReal_coe] using hc, fun e => ?_⟩
    exact (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) (mul_pos hG hχ).le)).trans
      (by simpa only [Real.toNNReal_coe] using hd e)
  have hcore := hCore (phasedCycleSum L β r i) (fun _ => 0) (corrLength L β) (cycleUnitU L β r)
    (A * flowLambda L β ^ (-a)) (B * flowLambda L β ^ (-2 : ℝ)) 0 hξ hU
    (by positivity) (by positivity) le_rfl
    (fun w hw => (hmain _ (hscale w hw)).1) (fun _ _ => contDiffAt_const)
    (fun w _ => by simpa only [Complex.ofReal_zero, sub_zero] using
      Auxiliary371.normalized_majorant hi hU (fun j hsum hj => hscalar j hi hsum hj) ((corrLength L β)⁻¹ • w))
    (fun w hw e => ((hmain _ (hscale w hw)).2 e).trans (le_of_eq (by ring)))
    (fun _ _ _ => by simp)
  simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero, add_zero, hξsq] at hcore
  have hpow := Auxiliary371.power_bound hlam hlam1 hA hB ha (show 0 ≤ t by positivity) hma
  have hspatial : |spatialCycleCoeff L β r i| ≤ C * flowLambda L β ^ (-(2 * a)) := by
    rw [spatialCycleCoeff, neg_div, abs_neg]
    calc
      _ ≤ _ := hcore
      _ ≤ 6 * |Cint| * (A * flowLambda L β ^ (-a) + (A * flowLambda L β ^ (-a)) ^ (1 - t) *
          (B * flowLambda L β ^ (-2 : ℝ)) ^ t) := by
        gcongr
        exact le_abs_self _
      _ ≤ C * flowLambda L β ^ (-(2 * a)) := by
        calc
          _ ≤ (6 * |Cint| * (A + A ^ (1 - t) * B ^ t)) * flowLambda L β ^ (-(2 * a)) := by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_left hpow (show 0 ≤ (6 : ℝ) * |Cint| by positivity)
          _ ≤ _ := by dsimp [C]; gcongr; linarith
  exact Auxiliary371.finish_bound hlam hlam1 haν haHalf hC hD hspatial hRate

end Z6
