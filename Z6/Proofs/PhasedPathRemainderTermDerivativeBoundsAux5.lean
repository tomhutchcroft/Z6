module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux6
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux7
import all Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import all Z6.Proofs.PathChordAndDomainSpatialMomentBoundsAux
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux2
import Z6.Proofs.CycleGeneratorChordBoundAux
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import Z6.Proofs.ClockCutTestsPassToLatticeAux2
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Assembly.MomentGenerator
import Z6.Assembly.SwitchingLemma

/-!
# Finiteness of the chord and domain budgets at a fixed scale

At a fixed subcritical intensity the normalized second rate moment of a joining pair and the
pivotal clock moments of an exterior cluster are finite, because the merger rate of a cluster is
at most its volume times the bond mass and every volume moment is finite. The pair estimate of the
coarse-history module then makes the extended chord and domain budgets finite.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary655

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

private abbrev Site := Fin 6 → ℤ

/-- The merger rate of a set is at most its volume times the bond mass. -/
private theorem mergeRate_le_vol {L : ℕ} {D : ℝ≥0∞}
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) ≤ D) (A B : Set Site) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) * D := by
  unfold mergeRate
  calc
    _ ≤ ∑' _ : A, D := tsum_le_tsum fun a => by
      refine (Auxiliary581.tsum_subtype_le (fun z => ENNReal.ofReal (interaction L (z - a.val))) B).trans ?_
      rw [Auxiliary581.tsum_sub_right (fun z => ENNReal.ofReal (interaction L z)) a.val]
      exact hJ
    _ = _ := ENNReal.tsum_set_const _ _

/-- The normalized second rate moment of a joining pair is finite at a fixed scale. -/
private theorem pairs_rate_ne_top {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) {d : ℝ}
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) ≤ ENNReal.ofReal d) :
    Auxiliary367.pairs L β (fun A F => (mergeRate L A F /
      ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) ≠ ⊤ := by
  have hχ : 0 < chiReal L β :=
    chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  let c := ENNReal.ofReal d / ENNReal.ofReal (flowG L β * chiReal L β)
  have hc : c ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  let f : Set Site → ℝ≥0∞ := fun A => ((A.encard : ℝ≥0∞) * c) ^ 2
  have hle : Auxiliary367.pairs L β (fun A F => (mergeRate L A F /
      ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) ≤ Auxiliary367.pairs L β (fun A _ => f A) := by
    unfold Auxiliary367.pairs rootBracket
    beta_reduce
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
      (tsum_le_tsum fun B => mul_le_mul' le_rfl ?_) _) _
    refine pow_le_pow_left₀ zero_le ?_ 2
    simp only [c, ENNReal.div_eq_inv_mul]
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (mergeRate_le_vol hJ _ _)
  refine ne_top_of_le_ne_top ?_ hle
  have hmg := (moment_generator hL hb).2.2.1 f
  unfold Auxiliary367.pairs Auxiliary367.size
  beta_reduce
  rw [hmg]
  refine ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ 2))).ne'
  have hv : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K) ≤
      volumeBiased L β (fun K => ENNReal.ofReal (flowG L β)⁻¹ * f K) := by
    unfold volumeBiased
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => mul_le_mul' le_rfl
      (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Auxiliary45.finLift_attachRate_one_bounds hL hb hG _).2) le_rfl)) _
  refine ne_top_of_le_ne_top ?_ hv
  unfold volumeBiased
  refine ENNReal.div_ne_top ?_ (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have he (ω : Bond → Bool) : ((cluster ω 0).encard : ℝ≥0∞) *
      (ENNReal.ofReal (flowG L β)⁻¹ * f (cluster ω 0)) =
      (ENNReal.ofReal (flowG L β)⁻¹ * c ^ 2) * ((cluster ω 0).encard : ℝ≥0∞) ^ 3 := by
    simp only [f]
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_ne_top (by finiteness) (lintegral_encard_pow_lt_top hb 3).ne

/-- The pivotal clock moments of an exterior cluster are finite at a fixed scale,
uniformly in the deleted set and the root. -/
private theorem pivotal_off_le {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : 0 < clockScale L β) (p : ℕ) (A : Finset Site) (x : Site) :
    (∫⁻ ω, ∑' v : clusterOff A ω x,
        Auxiliary367.dist (clockScale L β) (closeAt A ω) x v ^ p ∂percolationMeasure L β) ≤
      susceptibility L β * ENNReal.ofReal
        ((1 / clockScale L β) ^ p * (volumeMoment L β (2 * p + 1)).toReal / chiReal L β) := by
  have hχ : 0 < chiReal L β :=
    chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have ha : 0 ≤ 1 / clockScale L β := by positivity
  have hvm := (volumeMoment_lt_top hb (2 * p + 1)).ne
  have hR : susceptibility L β * ENNReal.ofReal
      ((1 / clockScale L β) ^ p * (volumeMoment L β (2 * p + 1)).toReal / chiReal L β) =
      ENNReal.ofReal ((1 / clockScale L β) ^ p) * volumeMoment L β (2 * p + 1) := by
    rw [show susceptibility L β = ENNReal.ofReal (chiReal L β) by
      rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne],
      ← ENNReal.ofReal_mul hχ.le, mul_div_cancel₀ _ hχ.ne',
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hvm]
  rw [hR]
  by_cases hx : x ∈ A
  · simp [clusterOff_of_mem hx]
  have hpt (ω : Bond → Bool) : (∑' v : clusterOff A ω x,
      Auxiliary367.dist (clockScale L β) (closeAt A ω) x v ^ p) ≤
      ENNReal.ofReal ((1 / clockScale L β) ^ p) *
        ((clusterOff A ω x).encard : ℝ≥0∞) ^ (2 * p + 1) := by
    calc
      _ ≤ ∑' _ : clusterOff A ω x, ENNReal.ofReal ((1 / clockScale L β) ^ p) *
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ (2 * p) := tsum_le_tsum fun v => by
        unfold Auxiliary367.dist
        rw [show (pivotalDist (closeAt A ω) x v : ℝ) / clockScale L β =
            (1 / clockScale L β) * (pivotalDist (closeAt A ω) x v : ℝ) by ring,
          ENNReal.ofReal_mul ha, ENNReal.ofReal_natCast, mul_pow, ENNReal.ofReal_pow ha,
          pow_mul]
        refine mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ p)
        have h := Auxiliary1016.pivotalDist_le (closeAt A ω) x v
        rwa [← clusterOff_of_notMem hx] at h
      _ = _ := by
        rw [ENNReal.tsum_set_const]
        ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 / clockScale L β) ^ p) *
        ((clusterOff A ω x).encard : ℝ≥0∞) ^ (2 * p + 1) ∂percolationMeasure L β :=
      lintegral_mono hpt
    _ = ENNReal.ofReal ((1 / clockScale L β) ^ p) * offMoment L β A (2 * p + 1) x :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (Auxiliary49.offMoment_le_volumeMoment L β A _ x hx)

/-- At a fixed scale the averaged chord and domain budgets are finite. -/
private theorem budgets_ne_top {n L j : ℕ} [NeZero n] {β : ℝ≥0} {C₁ C₂ : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < β)
    (hG : 0 < flowG L β) (hξ : 0 < corrLength L β) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hbond : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (hmom : twoPointMoment L β (2 * j) + sigmaMoment L β (2 * j) ≤
      C₁ * corrLength L β ^ (2 * j))
    (hmomp : twoPointMoment L β (2 * j * (2 * (n - 1 + 2))) +
        sigmaMoment L β (2 * j * (2 * (n - 1 + 2))) ≤
      C₂ * corrLength L β ^ (2 * j * (2 * (n - 1 + 2)))) :
    pathTest L β (fun (A : Auxiliary580.T n) u v => aux36_deficit_cost L β (2 * j) (corrLength L β)
      (pathUnion A) u v * Auxiliary1100.chords L A) ≠ ⊤ ∧
    pathTest L β (fun (A : Auxiliary580.T n) u v =>
      aux36_domain_cost L β (2 * j) (corrLength L β) (pathUnion A) u v) ≠ ⊤ := by
  let m := 2 * j
  let p := 2 * (n - 1 + 2)
  let ξ := corrLength L β
  let d : ℝ := 2 ^ m
  have hχ : 0 < chiReal L β :=
    chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hd : 0 < d := by positivity
  have hJ : (∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z) ≤ ENNReal.ofReal d :=
    Auxiliary581.weighted_interaction_mass hL _ _ (aux36_weight_bond hξ hbond)
  have hJ0 : (∑' z, ENNReal.ofReal (interaction L z)) ≤ ENNReal.ofReal d :=
    (tsum_le_tsum fun z => le_mul_of_one_le_right zero_le (aux36_weight_one m hξ z)).trans hJ
  have hS₁ := aux36_weight_mass (m := m) hL hb hξ le_rfl hC₁ hmom
  have hSp := aux36_weight_mass (m := m * p) hL hb hξ le_rfl hC₂ hmomp
  have hsw := Auxiliary631.switchingFactor_pos hL hb₀
  have hs : 0 < clockScale L β := div_pos (mul_pos hG hχ) hsw
  have hY := pairs_rate_ne_top hL hb hG hJ0
  have hp := aux36_pair_budget (n := n) (m := m) (p := p) hL hb hb₀ hξ le_rfl hd
    ENNReal.toReal_nonneg (by positivity) (by positivity) hG (aux36_weight_bond hξ hbond)
    (fun A x => pivotal_off_le hb hs p A x) hSp (ENNReal.ofReal_toReal hY).ge
  have hc := aux36_chord_mass hξ hb (fun R hR F hF => ((switching_lemma hL hb₀ hb).1 R hR F hF).2)
    hsw hd (by positivity) hG hχ hJ hS₁ hp
  have hdm := aux36_domain_mass hL hb hb₀ hξ hd (by positivity) hG hχ hJ hS₁ hp
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((pathTest_le hb _).trans hc),
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((pathTest_le hb _).trans hdm)⟩

end Z6.Auxiliary655
