module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder

public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
public import Z6.Proofs.ScalarTwoMarkCycleDescentAux
public import Z6.Proofs.ScalarThreeMarkCycleDescentAux
import all Z6.Proofs.ScalarThreeMarkCycleDescentAux
import all Z6.Proofs.ScalarCycleHierarchyOnEntryHistory
import all Z6.Proofs.ScalarTwoMarkCycleNormalizedHierarchy
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.StoppedMarkedEnergyBarrierAux
import Z6.Assembly.MarkedCycleExactMergerExpansion

import Z6.Proofs.ScalarCycleTopRankValues

/-!
# Scalar cycle descent on a coarse history

We keep the small coefficient perturbations on the left of both systems. This allows polynomial
initial data, even when the exponent exceeds one.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2654
open Auxiliary410 (val₂ error₂ env)
open Auxiliary411 (val₃ aim err lower tilt row raw₃ extra)
noncomputable section

variable {L R r : ℕ}

-- Analyticity supplies differentiability even at stationary values of the coupling.
private theorem unit_deriv {L : ℕ} {b : ℝ≥0} (r : ℕ)
    (hb : 0 < (b : ℝ)) (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hL : 1 ≤ L) :
    let H := flowG L b * chiReal L b
    let θ := r * gRate L b + timeDeriv L (flowLambda L) b / flowLambda L b
    HasDerivAt (fun x : ℝ => cycleUnitU L x.toNNReal r)
      (H * cycleUnitU L b r * (1 + r + θ)) (b : ℝ) := by
  intro H θ
  have hc := chiReal_pos hs
  have hp : 0 < H := mul_pos hg hc
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L b ⟨hb, hs⟩).differentiableAt
  have hG : DifferentiableAt ℝ (flowG L) (b : ℝ) := by
    have hχ' := ((Auxiliary269.analyticOnNhd_chiReal L).deriv b ⟨hb, hs⟩).differentiableAt
    refine (hχ'.div (hχ.pow 2) (pow_ne_zero 2 hc.ne')).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hb] with x hx
    exact flowG_eq_deriv L hx
  have dχ : HasDerivAt (chiReal L) (chiReal L b * H) (b : ℝ) := by
    convert hχ.hasDerivAt using 1
    rw [show deriv (chiReal L) b = flowG L b * chiReal L b ^ 2 from
      ((eq_div_iff (pow_ne_zero 2 hc.ne')).mp (flowG_eq_deriv L hb)).symm]
    unfold H
    ring
  have dG : HasDerivAt (flowG L) (flowG L b * H * gRate L b) (b : ℝ) := by
    convert hG.hasDerivAt using 1
    rw [gRate, timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb),
      (hG.hasDerivAt.log hg.ne').deriv]
    unfold H
    field_simp
  have dl : HasDerivAt (flowLambda L) (H * timeDeriv L (flowLambda L) b) (b : ℝ) := by
    rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)]
    rw [mul_div_cancel₀ _ hp.ne']
    exact (StoppedMarkedEnergyBarrierAuxAlt.aux26_analyticOnNhd_flowLambda hL b ⟨hb, hs⟩).differentiableAt.hasDerivAt
  have dH : HasDerivAt (fun x => flowG L x * chiReal L x)
      (H * (H * (1 + gRate L b))) (b : ℝ) := by
    convert dG.mul dχ using 1
    unfold H
    ring
  have dP : HasDerivAt (fun x => (flowG L x * chiReal L x) ^ r)
      (H ^ r * r * (H * (1 + gRate L b))) (b : ℝ) := by
    convert dH.pow r using 1
    change _ = (r : ℝ) * H ^ (r - 1) * _
    cases r with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun x =>
    chiReal L x * (flowG L x * chiReal L x) ^ r * flowLambda L x) ?_
  · convert (dχ.mul dP).mul dl using 1
    unfold cycleUnitU θ H
    simp only [Pi.mul_apply]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hb] with x hx
    simp only [cycleUnitU, Real.coe_toNNReal _ hx.le]

private theorem normalized_eq {L : ℕ} {b : ℝ≥0} {r : ℕ} [NeZero r] (i : Fin r)
    (hb : 0 < (b : ℝ)) (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hL : 1 ≤ L) (E : ℝ)
    (h : HasDerivWithinAt (fun x : ℝ => (cycleSum L x.toNNReal r (markVector [0, i])).toReal)
          (2 * flowG L b * chiReal L b * (cycleSum L b r (markVector [0, i])).toReal +
            ((i.val : ℝ) + 1) * (cycleSum L b (r + 1) (markVector [0, i.succ])).toReal +
            ((r : ℝ) - i.val + 1) * (cycleSum L b (r + 1) (markVector [0, i.castSucc])).toReal +
            E) (Ici 0) (b : ℝ)) :
    let c := fun (x : ℝ) (n : ℕ) [NeZero n] (j : Fin n) =>
      normalizedCycleSum L x.toNNReal n (markVector [0, j])
    DifferentiableAt ℝ (fun x => c x r i) (b : ℝ) ∧
    timeDeriv L (fun x => c x r i) b + ((r : ℝ) - 1) * c b r i -
      (((i.val : ℝ) + 1) * c b (r + 1) i.succ +
        ((r : ℝ) - i.val + 1) * c b (r + 1) i.castSucc) =
      E / (flowG L b * chiReal L b * cycleUnitU L b r) -
        (r * gRate L b + timeDeriv L (flowLambda L) b / flowLambda L b) * c b r i := by
  have hc := chiReal_pos hs
  have hu : 0 < cycleUnitU L b r := by unfold cycleUnitU; positivity
  have hn : cycleUnitU L (b : ℝ).toNNReal r ≠ 0 := by
    simpa only [Real.toNNReal_coe] using hu.ne'
  have dq := (h.hasDerivAt (Ici_mem_nhds hb)).div (unit_deriv r hb hs hg hl hL) hn
  have hnext : cycleUnitU L b (r + 1) = flowG L b * chiReal L b * cycleUnitU L b r := by
    unfold cycleUnitU
    rw [pow_succ]
    ring
  simp only [Auxiliary197.two_eq, Real.toNNReal_coe]
  refine ⟨dq.differentiableAt, ?_⟩
  rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)]
  simp only [Real.toNNReal_coe] at dq
  erw [dq.deriv]
  rw [hnext, mul_assoc 2 (flowG L b)]
  exact Auxiliary197.quotient_identity (mul_pos hg hc) hu _ _ _ _ _ _ _

private theorem unit_deriv₃ {b : ℝ≥0} (r : ℕ)
    (hb : 0 < (b : ℝ)) (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hL : 1 ≤ L) :
    let H := flowG L b * chiReal L b
    HasDerivAt (fun x : ℝ => cycleUnitU L x.toNNReal r * zetaReal L x.toNNReal)
      (H * (cycleUnitU L b r * zetaReal L b) * (3 + r + tilt L r b)) (b : ℝ) := by
  intro H
  have hc := chiReal_pos hs
  have hz := zero_lt_one.trans_le (one_le_zetaReal hs)
  have hv : 0 < flowV L b := div_pos hz (by positivity)
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L b ⟨hb, hs⟩).differentiableAt
  have dχ : HasDerivAt (chiReal L) (chiReal L b * H) (b : ℝ) := by
    convert hχ.hasDerivAt using 1
    rw [show deriv (chiReal L) b = flowG L b * chiReal L b ^ 2 from
      ((eq_div_iff (pow_ne_zero 2 hc.ne')).mp (flowG_eq_deriv L hb)).symm]
    unfold H
    ring
  have logD (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f b) (hp : 0 < f b) :
      HasDerivAt f (f b * H * timeDeriv L (fun x => Real.log (f x)) b) (b : ℝ) := by
    convert hf.hasDerivAt using 1
    rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb),
      (hf.hasDerivAt.log hp.ne').deriv]
    unfold H
    field_simp
  have dH : HasDerivAt (fun x => flowG L x * chiReal L x)
      (H * (H * (1 + gRate L b))) (b : ℝ) := by
    convert (logD _ (Auxiliary645.differentiableAt_flowG hb hs) hg).mul dχ using 1
    unfold H gRate
    ring
  have dP : HasDerivAt (fun x => (flowG L x * chiReal L x) ^ r)
      (H ^ r * r * (H * (1 + gRate L b))) (b : ℝ) := by
    convert dH.pow r using 1
    change _ = (r : ℝ) * H ^ (r - 1) * _
    cases r with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  have dZ : HasDerivAt (zetaReal L) (zetaReal L b * H * (2 + vRate L b)) (b : ℝ) := by
    refine HasDerivAt.congr_of_eventuallyEq (f := fun x => flowV L x * chiReal L x ^ 2) ?_ ?_
    · convert (logD _ (Auxiliary645.differentiableAt_flowV hb hs) hv).mul (dχ.pow 2) using 1
      unfold vRate
      simp only [Pi.pow_apply]
      change _ = zetaReal L b / chiReal L b ^ 2 * H * _ * _ + zetaReal L b / chiReal L b ^ 2 * _
      field_simp
      ring
    filter_upwards [hχ.continuousAt.eventually_ne hc.ne'] with x hx
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hx)).symm
  have dl : HasDerivAt (flowLambda L) (H * timeDeriv L (flowLambda L) b) (b : ℝ) := by
    rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)]
    rw [mul_div_cancel₀ _ (mul_pos hg hc).ne']
    exact (StoppedMarkedEnergyBarrierAuxAlt.aux26_analyticOnNhd_flowLambda hL b ⟨hb, hs⟩).differentiableAt.hasDerivAt
  refine HasDerivAt.congr_of_eventuallyEq (f := fun x =>
    chiReal L x * (flowG L x * chiReal L x) ^ r * flowLambda L x * zetaReal L x) ?_ ?_
  · convert (((dχ.mul dP).mul dl).mul dZ) using 1
    unfold cycleUnitU tilt H
    simp only [Pi.mul_apply]
    field_simp
    ring
  filter_upwards [lt_mem_nhds hb] with x hx
  simp only [cycleUnitU, Real.coe_toNNReal _ hx.le]

private theorem normalized {b : ℝ≥0} [NeZero r] (m : Fin 3 → Fin r)
    (hm : 2 ≤ (Finset.univ.image m).card) (hb : 0 < (b : ℝ))
    (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hL : 1 ≤ L) (E : ℝ)
    (h : HasDerivWithinAt (fun x : ℝ => raw₃ L x.toNNReal m)
      (3 * flowG L b * chiReal L b * raw₃ L b m + row m (raw₃ L b) + extra L b m + E)
      (Ici 0) (b : ℝ)) :
    DifferentiableAt ℝ (val₃ L m) (b : ℝ) ∧
    err L m b = E / (flowG L b * chiReal L b * cycleUnitU L b r * zetaReal L b) -
      tilt L r b * val₃ L m b + vRate L b / 3 * lower L m b := by
  have hc := chiReal_pos hs
  have hu : 0 < cycleUnitU L b r := by unfold cycleUnitU; positivity
  have hz := zero_lt_one.trans_le (one_le_zetaReal hs)
  have hn : cycleUnitU L (b : ℝ).toNNReal r * zetaReal L (b : ℝ).toNNReal ≠ 0 := by
    simpa only [Real.toNNReal_coe] using (mul_pos hu hz).ne'
  have dq := (h.hasDerivAt (Ici_mem_nhds hb)).div (unit_deriv₃ r hb hs hg hl hL) hn
  have eq : val₃ L m = fun x : ℝ =>
      raw₃ L x.toNNReal m / (cycleUnitU L x.toNNReal r * zetaReal L x.toNNReal) :=
    funext fun x => Auxiliary411.val_eq _ x _
  refine ⟨eq.symm ▸ dq.differentiableAt, ?_⟩
  unfold err
  rw [Auxiliary411.row_eq, eq, timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)]
  simp only [Real.toNNReal_coe] at dq ⊢
  erw [dq.deriv]
  rw [Auxiliary411.extra_eq m hm b hu, mul_assoc 3 (flowG L b), mul_assoc _ (cycleUnitU L b r)]
  exact Auxiliary411.algebra (mul_pos hg hc) (mul_pos hu hz) _ _ _ _ _ _ _

abbrev slope (L r : ℕ) (x : ℝ) :=
  r * gRate L x + timeDeriv L (flowLambda L) x / flowLambda L x

abbrev cost (R : ℕ) : ℝ := 3 + (R : ℝ) + (R : ℝ) * R

-- Pointwise version of the signed remainder step in MarkedCycleGeneratorWithRemainderV2.
theorem equations {β : ℝ≥0} [NeZero r] {B : ℝ} (hL : 1 ≤ L) (hr : 2 ≤ r) (hrR : r ≤ R)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb0 : 0 < (β : ℝ))
    (hl : 0 < flowLambda L β) (hB : 0 ≤ B) (hs : Auxiliary155.SeedControl L β r B) :
    (∀ i : Fin r, i ≠ 0 → DifferentiableAt ℝ (val₂ L i) (β : ℝ) ∧
      |error₂ L i β + slope L r β * val₂ L i β| ≤ cost R * B) ∧
    (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      DifferentiableAt ℝ (val₃ L m) (β : ℝ) ∧
      |err L m β + tilt L r β * val₃ L m β - vRate L β / 3 * lower L m β| ≤ cost R * B) := by
  have hbc : ENNReal.ofReal β < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hbc
  have hG := Auxiliary243.flowG_pos hL hb
  have hg := mul_pos hG hχ
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hbc)
  have hU : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hex := marked_cycle_exact_merger_expansion L hL β hb r hr
  have hcost : 3 + (r : ℝ) + (r : ℝ) * r ≤ cost R := by
    unfold cost
    gcongr
  constructor
  · intro i hi
    have h := Auxiliary155.signed_remainder_bound hb hg hU hζ hB hs.1 hs.2
      [0, i] (Or.inl rfl) ⟨0, by simp, i, by simp, Ne.symm hi⟩
      (by simpa only [Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal] using (hex.1 i hi).2.1)
    simp only [Auxiliary155.cycleRemainder, Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal,
      Auxiliary155.markScale, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
      Nat.reduceEqDiff, ite_false, mul_one, Nat.cast_ofNat] at h
    obtain ⟨hd, he⟩ := normalized_eq i hb0 hbc hG hl hL _ (hex.1 i hi).2.2
    refine ⟨hd, ?_⟩
    unfold error₂ slope val₂
    rw [he, sub_add_cancel, abs_div, abs_of_pos (mul_pos hg hU)]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hcost]) hB)
  · intro m hm
    have h := Auxiliary155.signed_remainder_bound hb hg hU hζ hB hs.1 hs.2
      (List.ofFn m) (Or.inr List.length_ofFn) (Auxiliary155.spread_of_image m hm)
      (by simpa only [Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal] using (hex.2 m hm).2.1)
    simp only [Auxiliary155.cycleRemainder, Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal,
      Auxiliary155.markScale, List.length_ofFn, ite_true, Nat.cast_ofNat] at h
    obtain ⟨hd, he⟩ := normalized m hm hb0 hbc hG hl hL _ (hex.2 m hm).2.2
    refine ⟨hd, ?_⟩
    rw [he, add_right_comm, sub_add_cancel, add_sub_cancel_right, abs_div,
      abs_of_pos (mul_pos (mul_pos hg hU) hζ)]
    exact h.trans (mul_le_mul_of_nonneg_right hcost hB)

/-- The differential inequality is needed only at contact with the barrier. -/
private theorem compare {x y D t k a : ℝ} {f : ℝ → ℝ} (hL : 1 ≤ L)
    (hx : 0 < x) (hxy : x ≤ y) (hy : ENNReal.ofReal y < criticalIntensity L)
    (hD : 0 < D) (ha : 1 ≤ a)
    (hf : ∀ z ∈ Icc x y, DifferentiableAt ℝ f z)
    (hi : |f x - k| ≤ env D t (flowTime L x))
    (he : ∀ z ∈ Icc x y, |f z - k| = env D t (flowTime L z) →
      |timeDeriv L f z + a * (f z - k)| < env D t (flowTime L z) / 2) :
    |f y - k| ≤ env D t (flowTime L y) := by
  have side (σ : ℝ) (hσ : |σ| = 1) : σ * (f y - k) ≤ env D t (flowTime L y) := by
    let B := fun z => env D t (flowTime L z)
    have dB (z) (hz : z ∈ Icc x y) :
        HasDerivAt B (-(B z / 2) * deriv (flowTime L) z) z := by
      have h := (Auxiliary774.differentiableAt_flowTime (hx.trans_le hz.1)
        ((ENNReal.ofReal_le_ofReal hz.2).trans_lt hy)).hasDerivAt
      convert (((h.const_sub t).div_const 2).exp.const_mul D) using 1 <;> try rfl
      unfold B env
      ring
    have df (z) (hz : z ∈ Icc x y) := (((hf z hz).hasDerivAt.sub_const k).const_mul σ)
    refine image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun z => σ * (f z - k)) (f' := fun z => σ * deriv f z)
      (B := B) (B' := fun z => -(B z / 2) * deriv (flowTime L) z)
      (fun z hz => (df z hz).continuousAt.continuousWithinAt)
      (fun z hz => (df z (Ico_subset_Icc_self hz)).hasDerivWithinAt)
      ((le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hi))
      (fun z hz => (dB z hz).continuousAt.continuousWithinAt)
      (fun z hz => (dB z (Ico_subset_Icc_self hz)).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hxy)
    intro z hz h
    have hz0 := hx.trans_le hz.1
    have hzc := (ENNReal.ofReal_le_ofReal hz.2.le).trans_lt hy
    have ht : 0 < deriv (flowTime L) z := by
      rw [Auxiliary774.deriv_flowTime hz0 hzc]
      exact mul_pos (Auxiliary774.flowG_pos' hL hz0.le hzc) (chiReal_pos hzc)
    have hB : 0 < B z := mul_pos hD (Real.exp_pos _)
    have hh : |f z - k| = B z := by
      calc
        _ = |σ * (f z - k)| := by rw [abs_mul, hσ, one_mul]
        _ = _ := by rw [h, abs_of_pos hB]
    have H := (le_abs_self (σ * (timeDeriv L f z + a * (f z - k)))).trans_lt
      (by rw [abs_mul, hσ, one_mul]; exact he z (Ico_subset_Icc_self hz) hh :
        |σ * (timeDeriv L f z + a * (f z - k))| < B z / 2)
    rw [mul_add, mul_left_comm σ a, h, timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hz0),
      derivWithin_of_mem_nhds (Ici_mem_nhds hz0), ← mul_div_assoc] at H
    exact (div_lt_iff₀ ht).mp (by linarith only [H, le_mul_of_one_le_left hB.le ha])
  exact abs_le.mpr ⟨neg_le.mp (by simpa using side (-1) (by simp)),
    by simpa using side 1 (by simp)⟩

private theorem k_le (hr : 2 ≤ r) : |cycleConst r| ≤ 1 := by
  have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (1 : ℝ) ≤ r - (1 : ℝ) := by linarith
  have h3 : (3 : ℝ) ≤ r + (1 : ℝ) := by linarith
  have hd : 6 ≤ ((r : ℝ) - 1) * r * (r + 1) := by
    calc
      (6 : ℝ) = 1 * 2 * 3 := by norm_num
      _ ≤ _ := by gcongr
  unfold cycleConst
  have hp : 0 < ((r : ℝ) - 1) * r * (r + 1) := by linarith
  rw [abs_of_pos (div_pos (by norm_num) hp), div_le_iff₀ hp, one_mul]
  exact hd

private theorem aim_le (hr : 2 ≤ r) (m : Fin 3 → Fin r) : |aim m| ≤ 3 := by
  have h := k_le (r := r+1) (by omega)
  unfold aim threeMarkConstDistinct threeMarkConstDoubled
  split
  · linarith only [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h, k_le hr]

private theorem product {d x k E B : ℝ} (hd : |d| ≤ E) (hd' : |d| ≤ 1/8)
    (hx : |x - k| ≤ B) (hk : |k| ≤ 3) :
    |d * x| ≤ B/8 + 3 * E := by
  rw [abs_mul]
  have ha : |x| ≤ B + 3 := calc
    |x| = |x - k + k| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx hk)
  have hb := (abs_nonneg _).trans hx
  linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg d),
    mul_le_mul_of_nonneg_right hd' hb, hd]

abbrev gain (R r : ℕ) : ℝ := (64 * ((R : ℝ) + 8)) ^ (R - r)

private theorem gain_ge (R r : ℕ) : 1 ≤ gain R r :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R])

private theorem budget (h : r < R) {E : ℝ} (hE : 0 < E) :
    8 * E + ((r : ℝ) + 4) * (gain R (r+1) * E) < gain R r * E / 8 := by
  have eq : gain R r = 64 * ((R : ℝ) + 8) * gain R (r+1) := by
    unfold gain
    rw [show R - r = R - (r+1) + 1 by omega, pow_succ']
  rw [eq]
  have hh := le_mul_of_one_le_left hE.le (gain_ge R (r+1))
  have hl : (r : ℝ) ≤ R := by exact_mod_cast h.le
  linarith only [hh, hE, mul_le_mul_of_nonneg_right hl (hE.le.trans hh),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (hE.le.trans hh)]

private theorem two_step [NeZero r] {x E : ℝ} (hr : 2 ≤ r) (h : r < R)
    (i : Fin r) (hi0 : i ≠ 0) (hE : 0 < E)
    (hs : |slope L r x| ≤ E) (hs' : |slope L r x| ≤ 1/8)
    (he : |error₂ L i x + slope L r x * val₂ L i x| ≤ E)
    (hc : |val₂ L i x - cycleConst r| = gain R r * E)
    (ih : ∀ j : Fin (r+1), j ≠ 0 →
      |val₂ L j x - cycleConst (r+1)| ≤ gain R (r+1) * E) :
    |timeDeriv L (val₂ L i) x + ((r : ℝ)-1) * (val₂ L i x - cycleConst r)| <
      gain R r * E / 2 := by
  have hp := product hs hs' hc.le ((k_le hr).trans (by norm_num))
  have h1 := ih i.succ (Fin.succ_ne_zero i)
  have h2 := ih i.castSucc (by simpa using hi0)
  have hi : (0:ℝ) ≤ i.val + (1:ℝ) := by positivity
  have hi' : (0:ℝ) ≤ (r:ℝ) - i.val + 1 := by
    have : (i.val : ℝ) ≤ r := by exact_mod_cast i.isLt.le
    linarith
  rw [show timeDeriv L (val₂ L i) x + ((r : ℝ)-1) * (val₂ L i x - cycleConst r) =
    (error₂ L i x + slope L r x * val₂ L i x) - slope L r x * val₂ L i x +
    (((i.val : ℝ) + 1) * (val₂ L i.succ x - cycleConst (r+1)) +
      ((r : ℝ) - i.val + 1) * (val₂ L i.castSucc x - cycleConst (r+1))) by
        unfold error₂
        linarith only [Auxiliary197.recurrence r hr]]
  apply lt_of_le_of_lt (abs_add_le _ _)
  apply lt_of_le_of_lt (add_le_add ((abs_sub _ _).trans (add_le_add he hp)) (abs_add_le _ _))
  rw [abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg hi']
  linarith only [budget h hE, mul_le_mul_of_nonneg_left h1 hi,
    mul_le_mul_of_nonneg_left h2 hi', hE,
    le_mul_of_one_le_left hE.le (gain_ge R (r+1)),
    le_mul_of_one_le_left hE.le (gain_ge R r)]

private theorem three_step [NeZero r] {x E : ℝ} (hr : 2 ≤ r) (h : r < R)
    (hxc : ENNReal.ofReal x < criticalIntensity L)
    (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card) (hE : 0 < E)
    (hs : |tilt L r x| ≤ E) (hs' : |tilt L r x| ≤ 1/8)
    (hv : |vRate L x / 3| ≤ E) (hv' : |vRate L x / 3| ≤ 1/8)
    (he : |err L m x + tilt L r x * val₃ L m x - vRate L x / 3 * lower L m x| ≤ E)
    (hc : |val₃ L m x - aim m| = 16 * (gain R r * E))
    (htwo : ∀ i : Fin r, i ≠ 0 → |val₂ L i x - cycleConst r| ≤ gain R r * E)
    (ih : ∀ n : Fin 3 → Fin (r+1), 2 ≤ (Finset.univ.image n).card →
      |val₃ L n x - aim n| ≤ 16 * (gain R (r+1) * E)) :
    |timeDeriv L (val₃ L m) x + r * (val₃ L m x - aim m)| < 16 * (gain R r * E) / 2 := by
  let K := if Function.Injective m then (0:ℝ) else cycleConst r
  have hK : |K| ≤ 3 := by
    unfold K
    split
    · norm_num
    exact (k_le hr).trans (by norm_num)
  have hge := le_mul_of_one_le_left hE.le (gain_ge R r)
  have hlow : |lower L m x - K| ≤ gain R r * E := by
    unfold lower K
    split
    · rw [sub_self, abs_zero]
      exact hE.le.trans hge
    next hn =>
      obtain ⟨i,hi,heq⟩ := Auxiliary409.lower_source (β := x.toNNReal) hxc m hm hn
      unfold Auxiliary411.support₂
      rw [heq]
      exact htwo i hi
  have hp := product hs hs' hc.le (aim_le hr m)
  have hvp := product hv hv' hlow hK
  have hrow := Auxiliary411.centered hr m hm (fun n => val₃ L n x)
    (mul_nonneg (by norm_num) (hE.le.trans (le_mul_of_one_le_left hE.le (gain_ge R (r+1))))) ih
  rw [show timeDeriv L (val₃ L m) x + r * (val₃ L m x - aim m) =
      (err L m x + tilt L r x * val₃ L m x - vRate L x / 3 * lower L m x) -
      tilt L r x * val₃ L m x + vRate L x / 3 * lower L m x + (lower L m x - K) +
      (row m (fun n => val₃ L n x) + K - r * aim m) by unfold err; ring]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add he hp)) hvp)) hlow)) hrow)) ?_
  linarith only [budget h hE, hge, hE]

/-- Local assumptions at each point between the initial and final intensities. -/
structure Controls (L R : ℕ) (z D : ℝ) : Prop where
  lam : 0 < flowLambda L z
  drift : ((R : ℝ) + 2) *
    (|gRate L z| + |vRate L z| + |timeDeriv L (flowLambda L) z / flowLambda L z|) ≤
      min D (1/8)
  seed : ∀ (l : ℕ) [NeZero l], 2 ≤ l → l < R → Auxiliary155.SeedControl L z.toNNReal l (D / cost R)
  top : ∀ (l : ℕ) [NeZero l], 2700 ≤ l → Even l → l ≤ R →
    (∀ i : Fin l, i ≠ 0 → |val₂ L i z - cycleConst l| ≤ D) ∧
    (∀ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card → |val₃ L m z - aim m| ≤ D) ∧
    |val₂ L (0 : Fin l) z - (cycleConst (l - 1) + 2 * cycleConst l)| ≤ D

private theorem rates {D z E : ℝ} (H : Controls L R z D) (hr : r ≤ R) (h : D ≤ E) :
    |slope L r z| ≤ min E (1/8) ∧ |tilt L r z| ≤ min E (1/8) ∧
      |vRate L z / 3| ≤ min E (1/8) := by
  have hd := H.drift.trans (min_le_min_right _ h)
  let g := gRate L z
  let v := vRate L z
  let d := timeDeriv L (flowLambda L) z / flowLambda L z
  have hh : (r : ℝ) * |g| + |d| + |v| ≤ min E (1/8) := by
    refine le_trans ?_ hd
    change _ ≤ ((R : ℝ) + 2) * (|g| + |v| + |d|)
    have hr' : (r : ℝ) ≤ R := by exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_right hr' (abs_nonneg g), abs_nonneg g, abs_nonneg v,
      abs_nonneg d, mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (abs_nonneg v),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (abs_nonneg d)]
  have hs : |slope L r z| ≤ (r : ℝ) * |g| + |d| := by
    unfold slope
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
  refine ⟨hs.trans ((le_add_of_nonneg_right (abs_nonneg v)).trans hh),
    (abs_add_le _ _).trans ((add_le_add_left hs _).trans hh), ?_⟩
  change |v / 3| ≤ _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith only [hh, abs_nonneg v, abs_nonneg d,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (abs_nonneg g)]

private theorem row_bounds {x y D : ℝ} (hL : 1 ≤ L)
    (hx : 0 < x) (hxy : x ≤ y) (hy : ENNReal.ofReal y < criticalIntensity L)
    (hD : 0 < D) (hR : 2700 ≤ R) (hev : Even R)
    (H : ∀ z ∈ Icc x y, Controls L R z D)
    (hini : ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R →
      (∀ i : Fin l, i ≠ 0 → |val₂ L i x - cycleConst l| ≤ env D (flowTime L y) (flowTime L x)) ∧
      ∀ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card →
        |val₃ L m x - aim m| ≤ env D (flowTime L y) (flowTime L x))
    (hr : 2 ≤ r) (hrR : r ≤ R) :
    ∀ [NeZero r], ∀ u ∈ Icc x y,
    (∀ i : Fin r, i ≠ 0 → |val₂ L i u - cycleConst r| ≤
      gain R r * env D (flowTime L y) (flowTime L u)) ∧
    ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |val₃ L m u - aim m| ≤ 16 * (gain R r * env D (flowTime L y) (flowTime L u)) := by
  let E := fun z => env D (flowTime L y) (flowTime L z)
  have low (z) (hz : z ∈ Icc x y) : D ≤ E z :=
    le_mul_of_one_le_right hD.le (Real.one_le_exp_iff.mpr
      (div_nonneg (sub_nonneg.mpr (Auxiliary774.flowTime_le_of_le hL (hx.le.trans hz.1) hz.2 hy))
        (by norm_num)))
  have upper (z) (hz : z ∈ Icc x y) := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy
  induction hrR using Nat.decreasingInduction with
  | self =>
    intro _ u hu
    obtain ⟨two,three,-⟩ := (H u hu).top R hR hev le_rfl
    have h := (low u hu).trans (le_mul_of_one_le_left (hD.le.trans (low u hu)) (gain_ge R R))
    exact ⟨fun i hi => (two i hi).trans h, fun m hm =>
      (three m hm).trans (h.trans (le_mul_of_one_le_left (hD.le.trans h) (by norm_num)))⟩
  | of_succ l hl ih =>
    intro inst
    have hc : 0 < cost R := by unfold cost; positivity
    have eq (z) (hz : z ∈ Icc x y) := by
      have hz0 := hx.trans_le hz.1
      have hc' := equations hL hr hl.le (β := z.toNNReal) (upper z hz)
        (by rwa [Real.coe_toNNReal _ hz0.le])
        (by rw [Real.coe_toNNReal _ hz0.le]; exact (H z hz).lam)
        (div_nonneg hD.le hc.le) ((H z hz).seed l hr hl)
      rw [Real.coe_toNNReal _ hz0.le, mul_div_cancel₀ _ hc.ne'] at hc'
      exact hc'
    have hgain := zero_lt_one.trans_le (gain_ge R l)
    have e0 := hD.trans_le (low x (left_mem_Icc.mpr hxy))
    have hinit := le_mul_of_one_le_left e0.le (gain_ge R l)
    have two (u) (hu : u ∈ Icc x y) (i : Fin l) (hi : i ≠ 0) :
        |val₂ L i u - cycleConst l| ≤ gain R l * E u := by
      have sub : Icc x u ⊆ Icc x y := fun _ hz => ⟨hz.1, hz.2.trans hu.2⟩
      change _ ≤ gain R l * (D * _)
      rw [← mul_assoc]
      refine compare (t := flowTime L y) (a := (l:ℝ)-1) hL hx hu.1 (upper u hu)
        (mul_pos hgain hD) (by linarith only [show (2:ℝ) ≤ l by exact_mod_cast hr])
        (fun z hz => ((eq z (sub hz)).1 i hi).1) ?_ ?_
      · unfold env
        rw [mul_assoc]
        exact ((hini l hr hl.le).1 i hi).trans hinit
      intro z hz h
      have hz' := sub hz
      have hs := le_min_iff.mp (rates (H z hz') hl.le (low z hz')).1
      unfold env at h ⊢
      rw [mul_assoc] at h ⊢
      exact two_step hr hl i hi (hD.trans_le (low z hz')) hs.1 hs.2
        (((eq z hz').1 i hi).2.trans (low z hz')) h (ih (by omega) z hz').1
    intro u hu
    refine ⟨two u hu, ?_⟩
    intro m hm
    have sub : Icc x u ⊆ Icc x y := fun _ hz => ⟨hz.1, hz.2.trans hu.2⟩
    change _ ≤ 16 * (gain R l * (D * _))
    rw [← mul_assoc, ← mul_assoc]
    refine compare (t := flowTime L y) (a := l) hL hx hu.1 (upper u hu)
      (by positivity) (by exact_mod_cast (show 1 ≤ l by omega))
      (fun z hz => ((eq z (sub hz)).2 m hm).1) ?_ ?_
    · unfold env
      rw [mul_assoc, mul_assoc]
      exact ((hini l hr hl.le).2 m hm).trans
        (hinit.trans (le_mul_of_one_le_left (e0.le.trans hinit) (by norm_num)))
    intro z hz h
    have hz' := sub hz
    obtain ⟨-, hs, hv⟩ := rates (H z hz') hl.le (low z hz')
    unfold env at h ⊢
    rw [mul_assoc, mul_assoc] at h ⊢
    exact three_step hr hl (upper z hz') m hm (hD.trans_le (low z hz'))
      (le_min_iff.mp hs).1 (le_min_iff.mp hs).2 (le_min_iff.mp hv).1 (le_min_iff.mp hv).2
      (((eq z hz').2 m hm).2.trans (low z hz')) h (two z hz') (ih (by omega) z hz').2

private theorem damp {j A c D s t : ℝ} (hj : 0 < j) (hj' : j ≤ 1)
    (hA : 0 < A) (hD : 4 ≤ D)
    (ht : s + 2 * (A + c) * Real.log (1 / j) ≤ t) :
    j ^ (-A) + 3 ≤ env (D * j ^ c) t s := by
  have hjA : 1 ≤ j ^ (-A) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj' (by linarith)
  have hJ : j ^ (-A - c) ≤ Real.exp ((t - s) / 2) := by
    rw [Real.rpow_def_of_pos hj, Real.exp_le_exp]
    rw [one_div, Real.log_inv] at ht
    linarith only [ht]
  have hd : 0 < D := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ D * j ^ c))
  rw [mul_assoc, ← Real.rpow_add hj, show c + (-A - c) = -A by ring]
  linarith only [hjA, mul_le_mul_of_nonneg_right hD (zero_le_one.trans hjA)]

/-- Descent from seed estimates and even boundary values with a single
history parameter. The delay and the constants are uniform in both endpoints. -/
theorem descent [NeZero r] {j A c D a b : ℝ} {βa β : ℝ≥0}
    (hL : 1 ≤ L) (hr : 2 ≤ r) (hR : max r 2700 ≤ R) (hev : Even R)
    (hj : 0 < j) (hj' : j ≤ 1) (hA : 0 < A) (hD : 4 ≤ D)
    (ha : (βa : ℝ≥0∞) < criticalIntensity L) (ha0 : 0 < (βa : ℝ))
    (hta : flowTime L βa = a) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (htb : flowTime L β ∈ Icc a b)
    (H : ∀ z : ℝ≥0, (z : ℝ≥0∞) < criticalIntensity L → flowTime L z ∈ Icc a b →
      Controls L R z (D * j ^ c))
    (hini : ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R →
      (∀ i : Fin l, i ≠ 0 → |normalizedCycleSum L βa l (markVector [0, i])| ≤ j ^ (-A)) ∧
      ∀ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card →
        |normalizedCycleSum L βa l (markVector (List.ofFn m))| ≤ j ^ (-A))
    (ht : a + 2 * (A + c) * Real.log (1 / j) ≤ flowTime L β) :
    (∀ i : Fin r, i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |val₂ L i β - cycleConst r| + |val₃ L m β - aim m| ≤ 17 * gain R r * D * j ^ c) ∧
    (2700 ≤ r → Even r → |val₂ L (0 : Fin r) β - (cycleConst (r - 1) + 2 * cycleConst r)| ≤
      17 * gain R r * D * j ^ c) := by
  obtain ⟨hrR,hlarge⟩ := max_le_iff.mp hR
  have hac : ENNReal.ofReal βa < criticalIntensity L := by simpa using ha
  have hbc : ENNReal.ofReal β < criticalIntensity L := by simpa using hb
  have hab := Auxiliary774.le_of_flowTime_le hL hac β.coe_nonneg (hta.le.trans htb.1)
  have hall (z) (hz : z ∈ Icc (βa : ℝ) (β : ℝ)) : Controls L R z (D * j ^ c) := by
    have hz0 := ha0.le.trans hz.1
    have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hbc
    have hz' : flowTime L z ∈ Icc a b :=
      ⟨hta.ge.trans (Auxiliary774.flowTime_le_of_le hL ha0.le hz.1 hzc),
        (Auxiliary774.flowTime_le_of_le hL hz0 hz.2 hbc).trans htb.2⟩
    simpa only [Real.coe_toNNReal _ hz0] using H z.toNNReal hzc
      (by rwa [Real.coe_toNNReal _ hz0])
  have hD' : 0 < D := by linarith
  have hpow := mul_pos hD' (Real.rpow_pos_of_pos hj c)
  have hbound := damp hj hj' hA hD ht
  rw [← hta] at hbound
  have init (l : ℕ) [NeZero l] (hl : 2 ≤ l) (hlR : l ≤ R) := by
    have H₂ (i : Fin l) (hi : i ≠ 0) :
        |val₂ L i βa - cycleConst l| ≤ env (D * j ^ c) (flowTime L β) (flowTime L βa) := by
      unfold val₂
      rw [Real.toNNReal_coe]
      exact (abs_sub _ _).trans ((add_le_add ((hini l hl hlR).1 i hi)
        ((k_le hl).trans (by norm_num))).trans hbound)
    have H₃ (m : Fin 3 → Fin l) (hm : 2 ≤ (Finset.univ.image m).card) :
        |val₃ L m βa - aim m| ≤ env (D * j ^ c) (flowTime L β) (flowTime L βa) := by
      unfold val₃
      rw [Real.toNNReal_coe]
      exact (abs_sub _ _).trans ((add_le_add ((hini l hl hlR).2 m hm)
        (aim_le hl m)).trans hbound)
    exact And.intro H₂ H₃
  obtain ⟨two, three⟩ := row_bounds hL ha0 hab hbc hpow hlarge hev hall init hr hrR
    β (right_mem_Icc.mpr hab)
  simp only [env, sub_self, zero_div, Real.exp_zero, mul_one] at two three
  constructor
  · intro i hi m hm
    exact (add_le_add (two i hi) (three m hm)).trans_eq (by ring)
  · intro hl he
    have hg : 1 ≤ 17 * gain R r := by linarith only [gain_ge R r]
    rw [mul_assoc (17 * gain R r)]
    exact ((H β hb htb).top r hl he hrR).2.2.trans (le_mul_of_one_le_left hpow.le hg)

/-- Start the descent after a preliminary wait for the high ranks.
Only distinct two-mark configurations and spread three-mark configurations
need polynomial control at that intermediate time. -/
theorem after_wait [NeZero r] {j c D a b K : ℝ} {βa β : ℝ≥0}
    (hL : 1 ≤ L) (hr : 2 ≤ r) (hR : max r 2700 ≤ R) (hev : Even R)
    (hj : 0 < j) (hj' : j ≤ 1) (hK : 0 ≤ K) (hD : 4 ≤ D)
    (ha : (βa : ℝ≥0∞) < criticalIntensity L) (ha0 : 0 < (βa : ℝ))
    (hta : flowTime L βa = a) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (htb : flowTime L β ∈ Icc a b)
    (H : ∀ z : ℝ≥0, (z : ℝ≥0∞) < criticalIntensity L → flowTime L z ∈ Icc a b →
      a + K * Real.log (1/j) ≤ flowTime L z → Controls L R z (D * j ^ c))
    (hini : ∀ z : ℝ≥0, (z : ℝ≥0∞) < criticalIntensity L → flowTime L z ∈ Icc a b →
      ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R →
      (∀ i : Fin l, i ≠ 0 → |normalizedCycleSum L z l (markVector [0, i])| ≤ j ^ (-(2:ℝ))) ∧
      ∀ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card →
        |normalizedCycleSum L z l (markVector (List.ofFn m))| ≤ j ^ (-(2:ℝ)))
    (ht : a + (K + 2 * (2 + c)) * Real.log (1 / j) ≤ flowTime L β)
    (hc : 0 < c) :
    (∀ i : Fin r, i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |val₂ L i β - cycleConst r| + |val₃ L m β - aim m| ≤ 17 * gain R r * D * j ^ c) ∧
    (2700 ≤ r → Even r → |val₂ L (0 : Fin r) β - (cycleConst (r - 1) + 2 * cycleConst r)| ≤
      17 * gain R r * D * j ^ c) := by
  let s := a + K * Real.log (1 / j)
  have hlog : 0 ≤ Real.log (1/j) := Real.log_nonneg ((one_le_div hj).mpr hj')
  have hs : a ≤ s := le_add_of_nonneg_right (mul_nonneg hK hlog)
  rw [add_mul K, ← add_assoc] at ht
  have hs' : s ≤ flowTime L β := (le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ 2 * (2+c)) hlog)).trans ht
  have hac : ENNReal.ofReal βa < criticalIntensity L := by simpa using ha
  have hbc : ENNReal.ofReal β < criticalIntensity L := by simpa using hb
  have hab := Auxiliary774.le_of_flowTime_le hL hac β.coe_nonneg (hta.le.trans htb.1)
  have hct : ContinuousOn (flowTime L) (Icc (βa:ℝ) (β:ℝ)) :=
    fun z hz => (Auxiliary774.differentiableAt_flowTime (ha0.trans_le hz.1)
      ((ENNReal.ofReal_le_ofReal hz.2).trans_lt hbc)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hzt⟩ := intermediate_value_Icc hab hct (show s ∈ Icc (flowTime L βa) (flowTime L β)
    from ⟨hta.le.trans hs, hs'⟩)
  have hz0 := ha0.trans_le hz.1
  have hz' : (z.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hz.2).trans_lt hbc
  have ht' : flowTime L z.toNNReal = s := by rwa [Real.coe_toNNReal _ hz0.le]
  have hzS : flowTime L z.toNNReal ∈ Icc a b := ht'.symm ▸
    (show s ∈ Icc a b from ⟨hs, hs'.trans htb.2⟩)
  exact descent hL hr hR hev hj hj' (by norm_num : (0:ℝ) < 2) hD hz'
    (by rwa [Real.coe_toNNReal _ hz0.le]) ht' hb ⟨hs',htb.2⟩
    (fun v hv hv' => H v hv ⟨hs.trans hv'.1,hv'.2⟩ hv'.1)
    (hini _ hz' hzS) ht

/-- Only the untested comparison and the untested profile at degrees two
and three enter the scalar boundary condition. -/
def Boundary (R L : ℕ) (β : ℝ≥0) (E : ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero k], 2700 ≤ 2*k → 2*k ≤ R →
    ∀ a : Fin (2*k) → ℕ, (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 3 →
    let p (d : ℕ) (x : ℝ) := if d = 0 then 1 else if d = 1 then x else x + 2*x^2
    let F := alternatingCycleMeasure L β k a (fun _ _ => 1)
    |exposureG L β (.cycle k) (0 : Fin (2*k)) a (fun _ _ _ _ => 1) - F| ≤ E ∧
    |F - ∫ z, profilePsi z ^ (2*k) * ∏ i, p (a i) (profilePsi z) ∂omegaMeasure| ≤ E

open Auxiliary2986.ScalarCycleTopRankValues in
theorem Boundary.top {β : ℝ≥0} {E D : ℝ} (h : Boundary R L β E)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hD : E+E ≤ D)
    (l : ℕ) [NeZero l] (hl : 2700 ≤ l) (he : Even l) (hle : l ≤ R) :
    (∀ i : Fin l, i ≠ 0 → |val₂ L i β - cycleConst l| ≤ D) ∧
    (∀ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card → |val₃ L m β - aim m| ≤ D) ∧
    |val₂ L (0 : Fin l) β - (cycleConst (l - 1) + 2 * cycleConst l)| ≤ D := by
  obtain ⟨k,rfl⟩ := even_iff_exists_two_mul.mp he
  have : NeZero k := ⟨by omega⟩
  simp only [val₂, val₃, aim, Real.toNNReal_coe]
  apply values hl
  intro s hs hs' hq
  obtain ⟨ha,hprod⟩ := mark_product s hq
  have ht := h k hl hle (markVector s) ha (by rwa [sum_markVector]) (by rwa [sum_markVector])
  rw [← genuine hb]
  refine (abs_sub_le _ _ _).trans ((add_le_add ht.1 ?_).trans hD)
  convert ht.2 using 3
  apply integral_congr_ae
  filter_upwards with z
  let f := fun d : ℕ => if d = 0 then (1:ℝ) else if d = 1 then profilePsi z
    else profilePsi z + 2 * profilePsi z ^ 2
  change _ = profilePsi z ^ (2*k) * ∏ i, f (markVector s i)
  unfold f
  rw [hprod, pow_add, mul_assoc]

end
end Auxiliary2654
end Z6
