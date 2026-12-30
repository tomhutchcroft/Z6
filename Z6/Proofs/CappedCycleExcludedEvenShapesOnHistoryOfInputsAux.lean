module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Sec6
public import Z6.Defs.EntryItems
public import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
public import Z6.Proofs.CappedCycleExcludedEvenShapesAux
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.SquareDiagram
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Single-position estimates for the capped alternating cycle on a history window

The scale lambda is replaced by a free positive x (the history scale j) and the good set is a free
translation invariant predicate.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary2719
open Z6.Auxiliary1283
open Auxiliary1208 (prob prob_total prob_ne_top volume_sum Freq)
open Auxiliary170 (Shape Site halfPow halfSq)

variable {L : ℕ} {β : ℝ≥0}

theorem good_shift_j (L : ℕ) (β : ℝ≥0) (t : ℝ) (D : Finset Site) (s : Site) :
    (boundaryOverlapWeight L β (s +ᵥ D) ≤ ENNReal.ofReal t) =
      (boundaryOverlapWeight L β D ≤ ENNReal.ofReal t) := by
  have ht : translationClass ((s +ᵥ D : Finset Site) : Set Site) = translationClass D := by
    rw [Finset.coe_vadd_finset]
    ext E
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x+s, add_vadd _ _ _⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x-s, by dsimp only; rw [← add_vadd, sub_add_cancel]⟩
  unfold boundaryOverlapWeight
  rw [ht]

theorem prob_bad_j (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {x : ℝ} (hx : 0 < x) {P : ℝ} (hP : 0 < P)
    (h : volumeBiased L β (boundaryOverlapWeight L β) ≤ ENNReal.ofReal (P * x ^ (3/5 : ℝ))) :
    (∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ ENNReal.ofReal (x ^ (1/100 : ℝ))
      then 0 else prob L β A) ≤ ENNReal.ofReal (P * x ^ (59/100 : ℝ)) := by
  let t := x ^ (1/100 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (mul_pos hP (Real.rpow_pos_of_pos hx _)).le, mul_assoc,
    show x ^ (59/100 : ℝ) * t = x ^ (3/5 : ℝ) by
      rw [← Real.rpow_add hx]; norm_num, ← ENNReal.tsum_mul_right]
  rw [volume_sum hb] at h
  refine le_trans (tsum_le_tsum fun A => ?_) h
  split_ifs with ha
  · simp
  · exact mul_le_mul_right (le_of_not_ge ha) _

theorem single_bound_j {m : ℕ} [NeZero m] (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ : (1/2 : ℝ) ≤ β) (hη : eta1 L β ≤ 1)
    (hB : ∀ A C, (bare L β A C).im = 0 ∧ 0 ≤ (bare L β A C).re ∧
      (bare L β A C).re ≤ (flowG L β)⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val))
    (ho : ∀ θ, op L β θ ≠ ⊤)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    {c P U : ℝ} (hc : 0 < c) (hP : 0 < P) (hU : 0 < U)
    (hG : c * x ^ (0.287 : ℝ) ≤ flowG L β)
    (good : Finset Site → Prop) (hgd : ∀ (D : Finset Site) (s : Site), good (s +ᵥ D) = good D)
    (hp : (∑' A : Shape, if good A.val then 0 else prob L β A) ≤
      ENNReal.ofReal (P * x ^ (59/100 : ℝ)))
    (hm : 2 ≤ m) (hint : (∫⁻ θ, op L β θ ^ (m-2) ∂nuMeasure L β) ≤ ENNReal.ofReal U)
    {n : ℕ} (hn : n ≤ 4) (p : Fin m) :
    ENNReal.ofReal (x ^ (-1/28800 : ℝ)) ^ n * singleMass L β good p ≤
      ENNReal.ofReal (P * (c⁻¹ ^ 2 * 4) * U / continuumC4 * x ^ (1/100 : ℝ)) := by
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hg := Auxiliary243.flowG_pos hL hb
  let b := ENNReal.ofReal (P * x ^ (59/100 : ℝ))
  let r := ENNReal.ofReal (flowG L β)⁻¹ ^ 2 * 4
  have hr : r ≠ ⊤ := by unfold r; finiteness
  have htr (θ) : ‖badTrace m L β good θ‖ₑ ≤ b*r * op L β θ^(m-2) := by
    rw [mul_assoc]
    exact (trace_bound hm hL hb (ho θ) hr (row_bound hL hb hη hB θ)
      (fun A => good A) (cycle_summable hL hb θ)).trans (mul_le_mul_left hp _)
  obtain ⟨hf,he⟩ := restricted_trace hL hb hβ _ hgd p
  have hi : ‖∫ θ, badTrace m L β good θ ∂nuMeasure L β‖ₑ ≤ b*r * ENNReal.ofReal U := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono htr).trans ?_)
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr)]
    exact mul_le_mul_right hint _
  have h4' : ‖(continuumC4 : ℂ)‖ₑ = ENNReal.ofReal continuumC4 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h4.le]
  rw [← Auxiliary93.enorm_real _ hf.ne, he, div_eq_mul_inv _ (continuumC4 : ℂ), eNorm_mul,
    eNorm_inv (by exact_mod_cast h4.ne'), h4']
  refine le_trans (mul_le_mul_right (mul_le_mul_left hi _) _) ?_
  have hr' : r = ENNReal.ofReal ((flowG L β)⁻¹ ^ 2 * 4) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity)]
    norm_num [r]
  unfold b
  rw [hr', ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv _ (ENNReal.ofReal continuumC4),
    ← ENNReal.ofReal_div_of_pos h4, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (exponent_bound hx hx1 hc hP hU hG hn)

theorem counted {m : ℕ} (hm : 704 ≤ m) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (J : Finset (Fin m)) (hJ : J.card ≤ 3) (hn : (∑ j, (a j + b j)) ≤ 4)
    (ht : ∀ j ∉ J, ∀ k, t j k = 1) :
    (Finset.univ.filter (fun j => 0 < a j)).card +
      (Finset.univ.filter (fun j => 0 < b j)).card ≤ 4 ∧
    2 ≤ (Finset.univ.filter fun j => a j = 0 ∧ b j = 0 ∧ ∀ k, t j k = 1).card := by
  have hc (d : Fin m → ℕ) : (Finset.univ.filter fun j => 0 < d j).card ≤ ∑ j, d j := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega
  constructor
  · rw [Finset.sum_add_distrib] at hn
    exact (Nat.add_le_add (hc a) (hc b)).trans hn
  let P := fun j => a j = 0 ∧ b j = 0 ∧ ∀ k, t j k = 1
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hu : (Finset.univ.filter fun j => ¬P j).card ≤ (∑ j, (a j + b j)) + J.card := by
    rw [show J.card = (Finset.univ.filter fun j => j ∈ J).card by simp,
      Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have aux : j ∉ J → ¬P j → a j ≠ 0 ∨ b j ≠ 0 := by
      intro hj he
      by_contra! e
      exact he ⟨e.1, e.2, ht j hj⟩
    split_ifs <;> first | omega | (have := aux (by assumption) (by assumption); omega)
  change 2 ≤ (Finset.univ.filter P).card
  omega

theorem cut_le {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (k : ℕ) :
    ENNReal.ofReal (if k = 0 ∨ z ≤ x then (z : ℂ)^k else 0).re ≤ ENNReal.ofReal x ^ k := by
  split_ifs with h
  · rw [← Complex.ofReal_pow, Complex.ofReal_re, ← ENNReal.ofReal_pow hx.le]
    rcases h with h|h
    · simp [h]
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hz h k)
  · simp

theorem op_finite (θ : UnitAddTorus (Fin 6))
    (h : F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33/32) :
    op L β θ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (show (33/32 : ℝ≥0∞) ≠ ⊤ by finiteness) (le_trans ?_ h)
  unfold F22.clusterOperatorNorm
  refine iSup_le fun v => iSup_le fun hv => le_iSup_of_le v ?_
  exact le_iSup_of_le (ENNReal.rpow_le_one hv (by norm_num)) le_rfl

theorem global_exclusion_j {m : ℕ} [NeZero m] {x : ℝ}
    (hx : 0 < x) {C C' : ℝ} (hC' : m * C ≤ C')
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j k, t j k ≤ 1)
    (good : Finset Site → Prop)
    (hs : ∀ p : Fin m, ENNReal.ofReal (x ^ (-1/28800 : ℝ)) ^ (∑ j, (a j + b j)) *
      singleMass L β good p ≤ ENNReal.ofReal (C * x ^ (1/100 : ℝ))) :
    let cap := x ^ (-1/28800 : ℝ)
    let Z := fun A : Finset Site => normalizedVolume L β A
    let cut := fun (k : Fin m → ℕ) j (A : Finset Site) =>
      ENNReal.ofReal (if k j = 0 ∨ Z A ≤ cap then (Z A : ℂ)^k j else 0).re
    pairMass L β (cut a) (cut b) t -
      pairMass L β (fun j A => if good A then cut a j A else 0) (cut b) t ≤
      ENNReal.ofReal (C' * x ^ (1/100 : ℝ)) := by
  intro cap Z cut
  have hb (k : Fin m → ℕ) (j) (A) : cut k j A ≤ ENNReal.ofReal cap ^ k j :=
    cut_le (Real.rpow_pos_of_pos hx _)
      (div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) _
  refine (exclude_all L β t ht _ _ a b _ (hb a) (hb b) _).trans
    ((Finset.sum_le_sum (fun p _ => hs p)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hx.le _))

theorem inv_le_of_le {j T : ℝ} (hj : 0 < j) (h : 1 / j ≤ T) : 1 / T ≤ j := by
  have hT : 0 < T := lt_of_lt_of_le (one_div_pos.mpr hj) h
  rw [div_le_iff₀ hT]
  calc (1 : ℝ) = j * (1 / j) := by field_simp
    _ ≤ j * T := mul_le_mul_of_nonneg_left h hj.le

end Z6.Auxiliary2719

end
