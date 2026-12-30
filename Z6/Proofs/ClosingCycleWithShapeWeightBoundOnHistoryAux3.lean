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

import all Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux
import all Z6.Proofs.SmallClusterSeededCycleAndPathAux
import all Z6.Proofs.DoubleMarkedCycleSeededRegion
import all Z6.Proofs.SmallClusterDoubleMarkedCycle
public import Z6.Proofs.CycleLongStretchSmallPieceMassAux
public import Z6.Proofs.FixedRankCrudeCycleBoundAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.DoubleMarkCycleSwitchingAlt
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import all Z6.Proofs.ClosingCycleShapeCapTail
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
/-!
# The small-cluster error for coincident marks

On the exceptional part of the switching integral use the extra positive power of complementary
volume remaining after the removal of the mark.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory

open Auxiliary372 (Site Shape E)
open Auxiliary1037 (cyc small middle rest test read_cycle)

private noncomputable def outside (L : ℕ) (β : ℝ≥0) (d : ℝ) (A F : Set Site) :=
  if d ≤ normalizedVolume L β F ∧ normalizedVolume L β A ≤ d⁻¹ then (0:ℝ≥0∞)
    else ENNReal.ofReal d⁻¹

private theorem outside_poly {R q : ℕ} (hr : 6 ≤ R) (hq : q = R - 2)
    {a b s d p : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (h : ¬(d ≤ b ∧ a ≤ d⁻¹)) :
    a * d⁻¹ * b ^ ((q : ℝ) / 2 - 1) * p ^ q ≤
      (1 + a) ^ 3 * (1 + s) ^ 2 * (1 + b) ^ R * (1 + p) ^ q := by
  have hq1 : (4:ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
  have hq2 : (q:ℝ) ≤ R := by exact_mod_cast (by omega : q ≤ R)
  have hp' {r : ℝ} (h0 : 0 ≤ r) (hR : r ≤ R) : b ^ r ≤ (1+b)^R := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hb.le (by linarith) h0).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hR)
  have hh : a ^ 2 ≤ (1+a)^3 * (1+s)^2 :=
    by apply sub_nonneg.mp; ring_nf; positivity
  apply mul_le_mul _ (pow_le_pow_left₀ hp (by linarith) _) (pow_nonneg hp _) (by positivity)
  rcases not_and_or.mp h with h | h
  · have he : d⁻¹ ≤ b⁻¹ := inv_anti₀ hb (le_of_not_ge h)
    have ha' : a ≤ (1+a)^3 * (1+s)^2 := by apply sub_nonneg.mp; ring_nf; positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha)
      (Real.rpow_nonneg hb.le _)).trans ?_
    rw [mul_assoc, mul_comm b⁻¹, ← div_eq_mul_inv, ← Real.rpow_sub_one hb.ne']
    exact mul_le_mul ha' (hp' (by linarith) (by linarith)) (by positivity) (by positivity)
  · have ha' : a * d⁻¹ ≤ a^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left (le_of_not_ge h) ha
    exact mul_le_mul (ha'.trans hh) (hp' (by linarith) (by linarith)) (by positivity) (by positivity)

private theorem outside_to_one {L R : ℕ} [NeZero R] (hL : 1 ≤ L) (hR : 6 ≤ R) (d : ℝ) (hd : 0 < d)
    {β : ℝ≥0} (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    let q := R - 2
    let g := Auxiliary530.gfull L β 3 2 R q
    cyc L β (0 : Fin R) (test (outside L β d)) ≤
        (2 : ℝ≥0∞) ^ (q + 1) * E L β (fun ω A F c y =>
          mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β) * g ω A F c y) /
          ENNReal.ofReal (flowLambda L β) := by
  intro q g
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hsub
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hsub)
  have hz (B : Shape) : 0 ≤ normalizedVolume L β B := div_nonneg ENNReal.toReal_nonneg hζ.le
  have hn : 0 < clockScale L β := by
    have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (NNReal.coe_pos.mpr hβ₀) (entryJ_pos hL)))
    exact div_pos (mul_pos hG hχ) (div_pos (entryJ_pos hL) he)
  have hK : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hmain := Auxiliary532.core L β (flowG L β) (chiReal L β) hG hχ ((2 : ℝ≥0∞) ^ q) hK
    (fun ω A F c y => g ω A F c y) (by
      intro ω A F hF c hc d hd y hy
      obtain ⟨x, rfl⟩ := hF
      have hxc : x ∈ cluster ω c := (mem_cluster_comm ω x c).1 hc
      have hdc : d ∈ cluster ω c := Auxiliary532.cl_trans hxc hd
      have hyc : y ∈ cluster ω c := Auxiliary532.cl_trans hxc hy
      have htri := Auxiliary532.pivotalDist_triangle hdc hyc
      exact Auxiliary532.ofReal_poly_le q (mul_nonneg hn.le (Real.sqrt_nonneg _))
        (by exact_mod_cast htri) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [pow_succ]
  refine le_trans ?_ (ENNReal.div_le_div_right hmain _)
  have hswitch := double_mark_cycle_switching_of_inputs @switching_lemma
    resolved_two_contact_mass_and_marginal L hL β hβ₀ hβ R
      (by omega) (outside L β d)
  dsimp only at hswitch
  unfold cyc test rest
  rw [hswitch, ← ENNReal.div_eq_inv_mul]
  apply ENNReal.div_le_div_right
  apply ENNReal.div_le_div_right
  unfold rootBracket
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _
  refine tsum_le_tsum fun F => tsum_le_tsum fun _ => tsum_le_tsum fun _ =>
    tsum_le_tsum fun X => tsum_le_tsum fun Y => mul_le_mul' le_rfl ?_
  let A := cluster ω 0
  let F' := F.val
  change _ * outside L β d A F' ≤ _
  by_cases h : d ≤ normalizedVolume L β F' ∧ normalizedVolume L β A ≤ d⁻¹
  · simp only [outside, ite_eq_left h, mul_zero, zero_le]
  rcases (hz F').eq_or_lt with hb | hb
  · change _ * ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F') * _ ≤ _
    simp only [← hb, div_zero, ENNReal.ofReal_zero, mul_zero, zero_mul, zero_le]
  have hh := switched_weight_le q (pivotalDist ω (Y 0) (Y 1)) hn (hz A) hb.le (Real.sqrt d⁻¹)
  rw [Real.sq_sqrt (by positivity)] at hh
  simp only [outside, ite_eq_right h]
  refine hh.trans ?_
  have hsp : 0 ≤ finLift (shapeSpread L β) A := by
    unfold finLift
    split
    · exact Auxiliary530.shapeSpread_nonneg _ _ _
    · exact le_rfl
  exact ENNReal.ofReal_le_ofReal (outside_poly hR (q := q) rfl (hz A) hb hsp
    (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hn.le (Real.sqrt_nonneg _))) h)

private theorem split_coincident {L R : ℕ} [NeZero R] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {u t d : ℝ} (hut : u ≤ t) (hd : 0 < d) :
    cyc L β (0 : Fin R) (small L β u) ≤
      cyc L β (0 : Fin R) (middle L β t d) +
      ENNReal.ofReal d * cyc L β (0 : Fin R) (test (outside L β d)) := by
  have hpoint (q : Fin R → Shape) : small L β u q ≤
      middle L β t d q + ENNReal.ofReal d * test (outside L β d) q := by
    unfold small
    split
    · rename_i h
      have hs : ∃ i, normalizedVolume L β (q i) < t :=
        h.imp fun i hi => hi.trans_le hut
      by_cases he : d ≤ normalizedVolume L β (rest q) ∧ normalizedVolume L β (q 0) ≤ d⁻¹
      · refine le_trans ?_ le_self_add
        simp [middle,hs,he]
      · refine le_trans ?_ le_add_self
        simp only [test,outside,ite_eq_right he,← ENNReal.ofReal_mul hd.le,
          mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, le_rfl]
    · exact zero_le
  simp only [read_cycle hb, Auxiliary574.anchored, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  calc
    _ ≤ percolationMeasure L β (Auxiliary574.tupleEvent A) *
          (cycleWeight L (Auxiliary574.shapes A) * (A 0).card ^ 2 *
            (middle L β t d (Auxiliary574.shapes A) +
            ENNReal.ofReal d * test (outside L β d) (Auxiliary574.shapes A))) *
          Auxiliary574.rootFactor 0 (A 0) * (ENNReal.ofReal (cycleUnitU L β R))⁻¹ := by
      gcongr
      exact hpoint _
    _ = _ := by ring

private theorem middle_bound {L R : ℕ} [NeZero R] {β : ℝ≥0} {γ j C : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hj : 0 < j)
    (hs : ∀ i k : Fin R, i ≠ k →
        Auxiliary1028.smallSum L β (j ^ γ) (markVector [i,k]) / ENNReal.ofReal (cycleUnitU L β R) ≤
          ENNReal.ofReal (C * j ^ (γ / 16))) :
    cyc L β (0 : Fin R) (middle L β (j ^ γ) (j ^ (γ / 64))) ≤
      ENNReal.ofReal ((Fintype.card {i : Fin R // i ≠ 0} : ℝ) * C * j ^ (γ / 32)) := by
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := β) (by simpa using hb))
  let s (q : Fin R → Shape) := ∃ i, normalizedVolume L β (q i) < j^γ
  let t (q : Fin R → Shape) := j ^ (γ / 64) ≤ normalizedVolume L β (rest q) ∧
    normalizedVolume L β (q 0) ≤ (j ^ (γ / 64))⁻¹
  have point (q) (hq : t q) : ((q 0).encard : ℝ≥0∞) ^ 2 ≤
      ENNReal.ofReal (j ^ (-(γ/64) - γ/64)) * ((q 0).encard : ℝ≥0∞) *
        ((rest q).encard : ℝ≥0∞) :=
    Auxiliary1035.volume_comparison (q 0) (rest q) hj hz hq.1 (by rw [Real.rpow_neg hj.le]; exact hq.2)
  refine le_trans ?_ (Auxiliary1035.scale_seeded (γ := γ) hj
    (fun i : {i : Fin R // i ≠ 0} =>
      Auxiliary1028.smallSum L β (j ^ γ) (markVector [0,i.val]) / ENNReal.ofReal (cycleUnitU L β R))
      (fun i => hs 0 i.val i.property.symm))
  unfold cyc
  rw [sum_markVector, show (([0,0] : List (Fin R)).length : ℤ) - 2 = 0 by simp,
    zpow_zero,mul_one]
  exact Auxiliary1035.bracket_bound (r := R) hb _ _ ENNReal.ofReal_ne_top
    (fun q => cycleWeight L q * (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, 0] i) *
      (if s q ∧ t q then 1 else 0))
    (fun (k : {i : Fin R // i ≠ 0}) q => cycleWeight L q *
      (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, k.val] i) * (if s q then 1 else 0))
    (fun q => Auxiliary1035.split_tuple L q _ (s q) (t q) (point q))

open Auxiliary374 (eventWeight) in
set_option linter.unusedVariables false in
private theorem small_error_of_seed (seeded : ∀ (R : ℕ) [NeZero R] (hR : 4 ≤ R) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1/1000)
    (K₀ c₀ C₀ M : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ),
    ∃ J : ℕ, 5 ≤ J ∧ ∃ C > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L →
      ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
      ∀ j : ℝ, 0 < j → j ≤ (16:ℝ)⁻¹ → 1 + flowTime L β ≤ j ^ (-K₀) →
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        c₀ * j ≤ flowLambda L β → c₀ ≤ G → flowB L β ≤ M →
        lossP L β < ⊤ → ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j →
        1 / 2 ≤ (β : ℝ) →
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) →
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) →
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) →
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) →
        (clockScale L β)⁻¹ ≤ j ^ 20 →
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        (∫⁻ ω, ∑' v : clusterOff U ω u, eventWeight m R (closeAt U ω) u v
          ∂percolationMeasure L β) / susceptibility L β ≤
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) →
      ∀ i k : Fin R, i ≠ k →
        Auxiliary1028.smallSum L β (j ^ γ) (markVector [i,k]) / ENNReal.ofReal (cycleUnitU L β R) ≤
          ENNReal.ofReal (C * j ^ (γ / 16)))
    (m : ℕ) [NeZero m] (hR : 6 ≤ 2*m) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1/1000)
    (K₀ c₀ C₀ M : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 5 ≤ J ∧ ∃ C > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L →
      ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
      ∀ j : ℝ, 0 < j → j ≤ (16:ℝ)⁻¹ → j ≤ (C₀^2)⁻¹ → 1 + flowTime L β ≤ j ^ (-K₀) →
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        c₀ * j ≤ flowLambda L β → flowLambda L β ≤ C₀ * j → c₀ ≤ G → flowB L β ≤ M →
        lossP L β < ⊤ → ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j →
        1 / 2 ≤ (β : ℝ) →
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) →
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) →
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) →
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) →
        (clockScale L β)⁻¹ ≤ j ^ 20 →
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        (∫⁻ ω, ∑' v : clusterOff U ω u, eventWeight m R (closeAt U ω) u v
          ∂percolationMeasure L β) / susceptibility L β ≤
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) →
      let g := ContactGraph.cycle m
      let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
      let marks := markVector [root, root]
      exposureG L β g root marks (fun _ A _ _ =>
        if cutoffWeight L β g (2*γ) A = 0 then 1 else 0) ≤ C * j ^ (γ/128) := by
  let R := 2 * m
  let q := R - 2
  let ε := γ / 128
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨J₁, hJ₁, C₁, hC₁, H₁⟩ := seeded (2*m) (by omega) γ hγ hγ'
    K₀ c₀ C₀ M hK₀ hc₀ hC₀ Cmom Cpiv
  obtain ⟨s, hs⟩ := exists_nat_ge ((K₀ + 1) / ε)
  obtain ⟨J, hJ, D, hD, H⟩ := large_moment (2*s+2) R q (by omega)
    (by unfold q R; omega) K₀ c₀ M hc₀ Cmom Cpiv
  let B := C₀ + C₀ + D
  have hB : 0 < B := by unfold B; positivity
  let W := 2 ^ (q+1) * B / c₀
  let A := (Fintype.card {i : Fin (2*m) // i ≠ 0} : ℝ) * C₁
  have hA : 0 ≤ A := by unfold A; positivity
  have hW : 0 < W := by unfold W; positivity
  refine ⟨max J₁ J, hJ.trans (le_max_right _ _), A + W, by positivity, ?_⟩
  intro L hL β hb j hj hj' hjC ht G χ ζ P Y Z hl hl' hg hM hP hPQ hβ hm hY hp he hcl hrow g root marks
  have hj1 : j ≤ 1 := hj'.trans (by norm_num)
  have hG := hc₀.trans_le hg
  have hβ₀ := NNReal.coe_pos.mp (show (0 : ℝ) < (β : ℝ) by linarith only [hβ])
  let d := j ^ (γ / 64)
  have hd : 0 < d := Real.rpow_pos_of_pos hj _
  have hY' : E L β (fun _ A F _ _ => Y A F ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) :=
    (congrArg (· / ENNReal.ofReal (G * χ ^ 2))
      (Auxiliary530.one_const_eq_pair L β (fun A F => Y A F ^ 2))).le.trans hY
  have htst := threshold hL hb hG hj hj1 hK₀ hε ((div_le_iff₀ hε).mp hs) hC₀ hD
    (Auxiliary530.gfull L β 3 2 R q) hP hPQ hY' (H L hL β hb hβ hg hM j hj ht
      (fun k hk hk' => hm k hk (hk'.trans (le_max_right _ _)))
      (fun k hk hk' => hp k hk (hk'.trans (le_max_right _ _))) he)
  have ho : cyc L β (0 : Fin (2*m)) (test (outside L β d)) ≤
      ENNReal.ofReal (W * j ^ (-ε)) := by
    refine (outside_to_one hL hR d hd hβ₀ hb hG).trans
      ((ENNReal.div_le_div (mul_le_mul' le_rfl htst) (ENNReal.ofReal_le_ofReal hl)).trans ?_)
    have h2 : (2 : ℝ≥0∞) ^ (q + 1) = ENNReal.ofReal (2 ^ (q + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    change (2 : ℝ≥0∞) ^ (q + 1) * ENNReal.ofReal (B * j ^ (1 - ε)) / _ ≤ _
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (mul_pos hc₀ hj),
      show 1 - ε = -ε + 1 by ring, Real.rpow_add hj, Real.rpow_one]
    unfold W
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
  have hseed := H₁ L hL β hb j hj hj' ht hl hg hM hP hPQ hβ
    (fun k hk hk' => hm k hk (hk'.trans (le_max_left _ _))) hY
    (fun k hk hk' => hp k hk (hk'.trans (le_max_left _ _))) he hcl hrow
  have hsmall : flowLambda L β ^ (2*γ) ≤ j ^ γ := by
    have hlam := (mul_pos hc₀ hj).trans_le hl
    rw [Real.rpow_mul hlam.le, Real.rpow_two]
    apply Real.rpow_le_rpow (by positivity) _ hγ.le
    refine (pow_le_pow_left₀ hlam.le hl' 2).trans ?_
    rw [mul_pow, sq j, ← mul_assoc]
    apply mul_le_of_le_one_left hj.le
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C₀^2)).mp (by simpa only [one_div] using hjC)
  refine Auxiliary457.small_genuine hb (2*γ) (markVector [0,0]) (by positivity) ?_
  refine (split_coincident (R := 2*m) hb hsmall hd).trans
    ((add_le_add (middle_bound hb hj hseed) (mul_le_mul' le_rfl ho)).trans ?_)
  rw [← ENNReal.ofReal_mul hd.le, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)) hA)) ?_
  unfold d ε
  rw [mul_left_comm, ← Real.rpow_add hj, show γ / 64 + -(γ / 128) = γ / 128 by ring]

end Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory
end Z6
