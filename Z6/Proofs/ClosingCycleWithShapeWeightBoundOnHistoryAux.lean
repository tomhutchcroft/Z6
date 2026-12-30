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
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux8
public import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.OneContactWeightedPolynomialThreshold
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.DoubleMarkCycleSwitchingAlt
public import Z6.Proofs.FixedRankCrudeCycleBoundAux
import all Z6.Proofs.ResolvedTwoContactMassAndMarginal
import all Z6.Proofs.ClosingCycleShapeCapTail
import all Z6.Proofs.ClosingCycleShapeMomentBounds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Assembly.LabelledParityExchange
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import all Z6.Proofs.CappedClosingCycleParityBoundAux
import all Z6.Proofs.CappedClosingCycleParityBound
import all Z6.Proofs.ClosingCycleWithShapeWeightBound

/-!
# Closing cycles on a coarse history

We use the fixed history parameter in the moment truncation. The polynomial time bound determines
how many pivotal moments are needed.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory

open Auxiliary372 (Site Shape E M2)

theorem moments {L : ℕ} {β : ℝ≥0} {C : ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hv : ∀ k : ℕ, 1 ≤ k → k ≤ 5 →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ C)
    (hs : volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ 2)) ≤
      ENNReal.ofReal C) :
    let Z := fun A : Finset Site => normalizedVolume L β A
    ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
      (fun A => Z A ^ 2 * shapeSpread L β A)} : Set (Finset Site → ℝ)),
      volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A)) ≤ ENNReal.ofReal C := by
  intro Z Φ hΦ
  have hz (k : ℕ) (hk : k ≤ 4) :
      volumeBiased L β (finLift fun A => ENNReal.ofReal (Z A ^ k)) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hv (k + 1) (by omega) (by omega)))
    rw [Nat.add_sub_cancel, ← Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]
    refine le_of_eq (Auxiliary257.volumeBiased_congr hβ fun A hA _ => ?_)
    rw [← hA.coe_toFinset, finLift_coe]
    apply ENNReal.ofReal_pow
    unfold Z normalizedVolume zetaReal chiReal
    positivity
  simp only [mem_insert_iff, mem_singleton_iff] at hΦ
  rcases hΦ with rfl | rfl | rfl
  · exact hz 2 (by decide)
  · exact hz 3 (by decide)
  have hc := finite_cluster_cs hβ (fun A => Z A ^ 2) (shapeSpread L β)
    (fun _ => sq_nonneg _) (Auxiliary530.shapeSpread_nonneg L β)
  simp only [← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] at hc
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine hc.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (hz 4 le_rfl) hh)
    (ENNReal.rpow_le_rpow hs hh)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ hh hh, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
    ENNReal.rpow_one]

-- The exponent of the loss here is K₀, independently of the test orders.
theorem large_moment (s R q : ℕ) (hs : 0 < s) (hq : 0 < q)
    (K₀ c₀ M : ℝ) (hc₀ : 0 < c₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 5 ≤ J ∧ ∃ C > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L →
      ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
      1 / 2 ≤ (β : ℝ) → c₀ ≤ flowG L β → flowB L β ≤ M →
      ∀ j : ℝ, 0 < j → 1 + flowTime L β ≤ j ^ (-K₀) →
        let χ := chiReal L β
        let ζ := zetaReal L β
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) →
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
        E L β (fun ω A F c y => Auxiliary530.gfull L β 3 2 R q ω A F c y ^ s) ≤
          ENNReal.ofReal (C * j ^ (-K₀)) := by
  let N := s * 3 + s * 2 + 1
  let J := max 5 (max (N + 1) (2 * (s * q) + 2 * (s * R) + 2))
  let Cv := 1 + ∑ k ∈ Finset.range (J + 1), |Cmom k|
  have cv : 0 < Cv := by unfold Cv; positivity
  have dom (k : ℕ) (hk : k ≤ J) : Cmom k ≤ Cv :=
    (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun i => |Cmom i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨Cs', H⟩ := Auxiliary529.perL_pos (s * q) (s * R) (Nat.mul_pos hs hq)
    Cv (Cpiv (2 * (s * q))) cv
  let Cs := |Cs'| + 1
  let Cm := (2 : ℝ) ^ (s * 3 + s * 2 + 2) * (2 * Cv + max Cv 0)
  have hCs : 0 < Cs := by unfold Cs; positivity
  have hCm : 0 < Cm := by unfold Cm; positivity
  refine ⟨J, le_max_left _ _, Cs * Cm * c₀⁻¹ * (max M 1) ^ (s * q), by positivity, ?_⟩
  intro L hL β hb hβ hg hM j hj ht χ ζ Z hm hp he
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ := zero_le_one.trans (one_le_zetaReal hb')
  have ht0 := flowTime_nonneg hb'
  have hG := hc₀.trans_le hg
  have hB := hβ.trans (beta_le_flowB hL hb)
  have hB0 : 0 ≤ flowB L β := (by norm_num : (0:ℝ) ≤ 1 / 2).trans hB
  have hv (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ J) :=
    And.intro (hm k hk hk').1 ((hm k hk hk').2.1.trans (dom _ hk'))
  have hh := H L β hL hb hβ hB ht0 hG (flowG_flowV_bounds hL hb).2.2.2
    (fun k hk hk' => hv k hk (by unfold J; omega))
    he (hp (2 * (s * q)) (by have := Nat.mul_pos hs hq; omega) (by unfold J; omega))
  have hvol (k : ℕ) (hk : k ≤ N) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
        ENNReal.ofReal Cv := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hb]
    exact ENNReal.ofReal_le_ofReal (hv (k + 1) (by omega) (by unfold J; omega)).2
  have hsp : volumeBiased L β (Auxiliary530.spreadLift L β N) ≤ ENNReal.ofReal Cv := by
    have hNJ : N ≤ J := by unfold J; omega
    have h := (hm N (by unfold N; omega) hNJ).2.2.trans (ENNReal.ofReal_le_ofReal (dom _ hNJ))
    simpa only [Auxiliary530.spreadLift, shapeSpread, corrLength_sq, div_eq_inv_mul] using h
  have hmom := Auxiliary530.moment_poly hb hζ s 3 2 Cv Cv cv.le
    (by simpa only [pow_zero] using hvol 0 (Nat.zero_le N)) (hvol N le_rfl) hsp
  have hκ : 0 ≤ clockScale L β := by
    have := entryJ_pos hL
    unfold clockScale switchingFactor
    exact div_nonneg (mul_nonneg hG.le hχ.le) (div_nonneg this.le
      (sub_nonneg.2 (Real.one_le_exp (mul_nonneg β.coe_nonneg this.le))))
  have hnum := Auxiliary530.one_numerator_le hL hb
    (fun A _ hA => cluster_conditioning_indep L β A 0 hA) 3 2 R q s
    (Cs * chiReal L β * (1 + flowTime L β) * flowB L β ^ (s * q))
    (Auxiliary530.pw_nonneg hζ 3 2)
    (fun _ => add_nonneg zero_le_one (div_nonneg ENNReal.toReal_nonneg hζ)) hκ
    (fun S u => (hh S u).trans (ENNReal.ofReal_le_ofReal (by
      have : Cs' ≤ Cs := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
      gcongr)))
  have hvb := volumeBiased_eq_tsum hb (fun A => ENNReal.ofReal (Auxiliary530.pw L β 3 2 A ^ s))
  have hvb' := congrArg (fun x => x * susceptibility L β) hvb
  rw [ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hb).ne] at hvb'
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  rw [← hvb', mul_comm _ (susceptibility L β)] at hnum
  have hbound := hnum.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmom))
  refine (Auxiliary530.final_calc hχ hG ht0 (pow_nonneg hB0 _) hCs.le hsusc hbound le_rfl).trans
    (ENNReal.ofReal_le_ofReal ?_)
  change Cs * Cm * _ * _ * _ ≤ _
  rw [mul_right_comm _ _ (j ^ (-K₀)), mul_right_comm (Cs * Cm) _ (j ^ (-K₀))]
  gcongr
  exact le_max_of_le_left hM

-- The first moment uses P + Q, and the second uses the triple-contact estimate.
private theorem threshold {L : ℕ} {β : ℝ≥0} {j K₀ ε C₀ D : ℝ} {s : ℕ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hj : 0 < j) (hj1 : j ≤ 1) (hK : 1 ≤ K₀) (hε : 0 < ε)
    (hs : K₀ + 1 ≤ (s : ℝ) * ε) (hC : 0 < C₀) (hD : 0 < D)
    (g : Auxiliary372.Label)
    (hP : lossP L β < ⊤)
    (hPQ : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j)
    (hY : E L β (fun _ A F _ _ => (mergeRate L A F /
      ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)))
    (hg : E L β (fun ω A F c y => g ω A F c y ^ (2 * s + 2)) ≤ ENNReal.ofReal (D * j ^ (-K₀))) :
    E L β (fun ω A F c y => mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β) *
      g ω A F c y) ≤ ENNReal.ofReal ((C₀ + C₀ + D) * j ^ (1 - ε)) := by
  let Y (A F : Shape) := mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hQ := (deficit_positivity hL hb).2.2.2.2.2.2.2.2
  have hy : E L β (fun _ A F _ _ => Y A F) ≤ ENNReal.ofReal (C₀ * j) := by
    have he := contact_marginal hG hχ (fun _ _ => 1)
    simp only [mul_one] at he
    refine le_trans (le_of_eq (congrArg (· / ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
      (Auxiliary530.one_const_eq_pair L β Y))) (he.symm.le.trans ?_)
    change lossP L β / ENNReal.ofReal _ ≤ _
    rw [← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hQ) (by positivity)).trans hPQ)
  let t := ENNReal.ofReal (j ^ (-ε))
  let K := ENNReal.ofReal (j ^ ((s : ℝ) * ε))
  have ht : t ^ s * K = 1 := by
    unfold t K
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hj.le, ← Real.rpow_add hj,
      show -ε * s + s * ε = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have h := Auxiliary531.bound_abstract (E L β)
    (fun f h hfh => Auxiliary531.one_mono L β _ f h hfh)
    (fun f h hf => Auxiliary531.one_add L β _ hb f h hf)
    (fun k hk f => Auxiliary531.one_scal L β _ k hk f)
    Y g (2 * s + 2) t K 1 (4 : ℝ≥0∞)⁻¹ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.one_ne_top (by simp)
    (fun ω A F c y => Auxiliary531.pointwise_bound _ _ _ _ _ _ s one_ne_zero ENNReal.one_ne_top
      (by simp) (by simp) (by rw [mul_one, ENNReal.mul_inv_cancel (by norm_num) (by simp)]) ht)
    (fun A _ _ x => ((Auxiliary531.meas_mergeRate_cluster L A x).div_const _).const_mul _)
    (fun A _ _ x => (((Auxiliary531.meas_mergeRate_cluster L A x).div_const _).pow_const 2).const_mul _)
  refine h.trans ?_
  have step {a b C : ℝ} (hc : 0 < C) (hab : 1 - ε ≤ a + b) :
      ENNReal.ofReal (j ^ a) * ENNReal.ofReal (C * j ^ b) ≤ ENNReal.ofReal (C * j ^ (1 - ε)) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hj]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hj hj1 hab) hc.le)
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), mul_one]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_mul' le_rfl hy).trans (by
      simpa only [Real.rpow_one] using step (a := -ε) (b := 1) hC (by linarith))
  · exact (mul_le_mul' le_rfl hY).trans (step hC (by linarith))
  · have h4 : (4 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
    exact (mul_le_mul' (mul_le_of_le_one_right' h4) hg).trans (step hD (by linarith))

-- The factor lost on removing the uniform mark is included in the hypothesis.
-- This also handles indicators at the marked position.
private theorem polynomial {L : ℕ} {β : ℝ≥0} {R q : ℕ} (hζ : 0 < zetaReal L β)
    (hq : q = R - 2) (hR : 4 ≤ R) {x : Finset Site → ℝ}
    (hx : ∀ A : Finset Site, normalizedVolume L β A * x A ^ 2 ≤
      (1 + normalizedVolume L β A) ^ 3 * (1 + shapeSpread L β A) ^ 2)
    (A F : Set Site) {p : ℝ} (hp : 0 ≤ p) :
    normalizedVolume L β A * (finLift x A) ^ 2 *
        normalizedVolume L β F ^ ((q : ℝ) / 2 - 1) * p ^ q ≤
      (1 + normalizedVolume L β A) ^ (3 : ℕ) *
        (1 + finLift (shapeSpread L β) A) ^ (2 : ℕ) *
        (1 + normalizedVolume L β F) ^ R * (1 + p) ^ q := by
  have hz (B : Set Site) : 0 ≤ normalizedVolume L β B :=
    div_nonneg ENNReal.toReal_nonneg hζ.le
  have hZA := hz A
  have hZF := hz F
  have h₁ : normalizedVolume L β A * (finLift x A) ^ 2 ≤
      (1 + normalizedVolume L β A) ^ (3 : ℕ) *
        (1 + finLift (shapeSpread L β) A) ^ (2 : ℕ) := by
    by_cases hA : A.Finite
    · rw [← hA.coe_toFinset, finLift_coe, finLift_coe]
      exact hx _
    · simp only [finLift, dite_eq_right hA, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      positivity
  have hq₀ : (2 : ℕ) ≤ q := by omega
  have hqR : q ≤ R := by omega
  have hq₀' : (2 : ℝ) ≤ q := by exact_mod_cast hq₀
  have hqR' : (q : ℝ) ≤ R := by exact_mod_cast hqR
  have h₂ : normalizedVolume L β F ^ ((q : ℝ) / 2 - 1) ≤
      (1 + normalizedVolume L β F) ^ R := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hZF (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  exact mul_le_mul (mul_le_mul h₁ h₂ (Real.rpow_nonneg hZF _) (by positivity))
    (pow_le_pow_left₀ hp (by linarith) _) (pow_nonneg hp _) (by positivity)

private theorem cycle_to_one {L R : ℕ} [NeZero R] (hL : 1 ≤ L) (hR : 4 ≤ R)
    {β : ℝ≥0} (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    let q := R - 2
    let Z := fun A : Finset Site => normalizedVolume L β A
    let g := Auxiliary530.gfull L β 3 2 R q
    ∀ x : Finset Site → ℝ, (∀ A, Z A * x A ^ 2 ≤ (1 + Z A) ^ 3 * (1 + shapeSpread L β A) ^ 2) →
      closingCycleFunctional L β R (fun A => ENNReal.ofReal (Z A ^ 2 * x A ^ 2)) /
          ENNReal.ofReal (cycleUnitU L β R) ≤
        (2 : ℝ≥0∞) ^ (q + 1) * E L β (fun ω A F c y =>
          mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β) * g ω A F c y) /
          ENNReal.ofReal (flowLambda L β) := by
  intro q Z g x hx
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
      (by omega) (fun A _ => ENNReal.ofReal ((finLift x A) ^ 2))
  dsimp only at hswitch
  have hmarks : (∑ j : Fin R, markVector [0, 0] j) = 2 := sum_markVector [0, 0]
  simp only [hmarks, Nat.cast_ofNat, sub_self, zpow_zero, mul_one, sum_coincident_marks,
    mul_assoc, volume_weight hζ] at hswitch
  simp only [closingCycleFunctional, Z, mul_assoc]
  rw [hswitch, ← ENNReal.div_eq_inv_mul]
  apply ENNReal.div_le_div_right
  apply ENNReal.div_le_div_right
  unfold rootBracket
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _
  refine tsum_le_tsum fun F => tsum_le_tsum fun _ => tsum_le_tsum fun _ =>
    tsum_le_tsum fun X => tsum_le_tsum fun Y => mul_le_mul' le_rfl ?_
  let A := cluster ω 0
  have hh := switched_weight_le q (pivotalDist ω (Y 0) (Y 1)) hn (hz A) (hz F.val) (finLift x A)
  simp only [mul_assoc] at hh
  refine hh.trans ?_
  have hpoly := polynomial hζ (q := q) rfl hR hx A F.val
    (div_nonneg (Nat.cast_nonneg (pivotalDist ω (Y 0) (Y 1)))
      (mul_nonneg hn.le (Real.sqrt_nonneg (normalizedVolume L β F.val))))
  simp only [mul_assoc] at hpoly
  unfold g Auxiliary530.gfull
  simp only [mul_assoc]
  exact ENNReal.ofReal_le_ofReal hpoly

/-- The three leading tests, both tails and the small marked-root test
all have the same polynomial majorant after removing a uniform mark. -/
theorem admissible {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    let Z := fun A : Finset Site => normalizedVolume L β A
    let S := shapeSpread L β
    let ok := fun Φ : Finset Site → ℝ => ∀ A, 0 ≤ Φ A ∧
      Φ A ≤ Z A * ((1 + Z A) ^ 3 * (1 + S A) ^ 2)
    (∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3), (fun A => Z A ^ 2 * S A)} :
      Set (Finset Site → ℝ)), ok Φ) ∧
    (∀ x ∈ ({Z, S} : Set (Finset Site → ℝ)), ok (fun A => Z A ^ 2 * x A ^ 2)) ∧
    (∀ t > (0 : ℝ), ok (fun A => if Z A < t then Z A ^ 2 / t else 0)) := by
  intro Z S ok
  have hn (A) : 0 ≤ Z A :=
    div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal (by simpa using hb)))
  have hs (A) : 0 ≤ S A := Auxiliary530.shapeSpread_nonneg L β _
  have base (A) : Z A ≤ Z A * ((1 + Z A) ^ 3 * (1 + S A) ^ 2) :=
    le_mul_of_one_le_right (hn A) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (hn A)))
      (one_le_pow₀ (le_add_of_nonneg_right (hs A))))
  refine ⟨?_, ?_, ?_⟩
  · intro Φ hΦ A
    have hz := hn A
    have hsp := hs A
    simp only [mem_insert_iff, mem_singleton_iff] at hΦ
    rcases hΦ with rfl | rfl | rfl <;> constructor <;>
      first | positivity | apply sub_nonneg.mp; ring_nf; positivity
  · intro x hx A
    have hz := hn A
    have hsp := hs A
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> constructor <;>
      first | positivity | apply sub_nonneg.mp; ring_nf; positivity
  · intro t ht A
    dsimp only
    split
    · rename_i h
      refine ⟨by positivity, le_trans ((div_le_iff₀ ht).mpr ?_) (base A)⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_left h.le (hn A)
    · exact ⟨le_rfl, (hn A).trans (base A)⟩

theorem tail (R : ℕ) [NeZero R] (hR : 4 ≤ R) (ε : ℝ) (hε : 0 < ε)
    (K₀ c₀ C₀ M : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 5 ≤ J ∧ ∃ C > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L →
      ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
      ∀ j : ℝ, 0 < j → j ≤ 1 → 1 + flowTime L β ≤ j ^ (-K₀) →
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
        let z := fun A : Finset Site => normalizedVolume L β A
        ∀ f : Finset Site → ℝ, (∀ A, 0 ≤ f A ∧
          f A ≤ z A * ((1 + z A) ^ 3 * (1 + shapeSpread L β A) ^ 2)) →
          closingCycleFunctional L β R (fun A => ENNReal.ofReal (f A)) /
            ENNReal.ofReal (cycleUnitU L β R) ≤ ENNReal.ofReal (C * j ^ (-ε)) := by
  let q := R - 2
  obtain ⟨s, hs⟩ := exists_nat_ge ((K₀ + 1) / ε)
  obtain ⟨J, hJ, D, hD, H⟩ :=
    large_moment (2 * s + 2) R q (by omega) (by unfold q; omega) K₀ c₀ M hc₀ Cmom Cpiv
  let B := C₀ + C₀ + D
  have hB : 0 < B := by unfold B; positivity
  refine ⟨J, hJ, 2 ^ (q + 1) * B / c₀, by positivity, ?_⟩
  intro L hL β hb j hj hj1 ht G χ ζ P Y Z hl hg hM hP hPQ hβ hm hY hp he z f hf
  let x := fun A => Real.sqrt (f A / z A ^ 2)
  have hz (A) : 0 ≤ z A :=
    div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal (by simpa using hb)))
  have heq (A) : f A = z A ^ 2 * x A ^ 2 := by
    dsimp only [x]
    rw [Real.sq_sqrt (div_nonneg (hf A).1 (sq_nonneg _))]
    by_cases ha : z A = 0
    · have h := (hf A).2
      rw [ha, zero_mul] at h
      rw [ha, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      exact le_antisymm h (hf A).1
    · field_simp
  have hx (A) : z A * x A ^ 2 ≤ (1 + z A) ^ 3 * (1 + shapeSpread L β A) ^ 2 := by
    rcases (hz A).eq_or_lt with ha | ha
    · rw [← ha, zero_mul]
      positivity
    · apply le_of_mul_le_mul_left _ ha
      rw [← mul_assoc, ← sq, ← heq]
      exact (hf A).2
  simp_rw [heq]
  have hG := hc₀.trans_le hg
  have hβ₀ := NNReal.coe_pos.mp (show (0 : ℝ) < (β : ℝ) by linarith only [hβ])
  have hY' : E L β (fun _ A F _ _ => Y A F ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) :=
    (congrArg (· / ENNReal.ofReal (G * χ ^ 2))
      (Auxiliary530.one_const_eq_pair L β (fun A F => Y A F ^ 2))).le.trans hY
  have htst := threshold hL hb hG hj hj1 hK₀ hε ((div_le_iff₀ hε).mp hs) hC₀ hD
    (Auxiliary530.gfull L β 3 2 R q) hP hPQ hY' (H L hL β hb hβ hg hM j hj ht hm hp he)
  refine (cycle_to_one hL (R := R) hR hβ₀ hb hG x hx).trans
    ((ENNReal.div_le_div (mul_le_mul' le_rfl htst) (ENNReal.ofReal_le_ofReal hl)).trans ?_)
  have h2 : (2 : ℝ≥0∞) ^ (q + 1) = ENNReal.ofReal (2 ^ (q + 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  change (2 : ℝ≥0∞) ^ (q + 1) * ENNReal.ofReal (B * j ^ (1 - ε)) / _ ≤ _
  rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (mul_pos hc₀ hj),
    show 1 - ε = -ε + 1 by ring, Real.rpow_add hj, Real.rpow_one]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

open Auxiliary2987.ClosingCycleWithShapeWeightBound in
-- Only the small genuine mass and the odd-first boundary error are used.
open Auxiliary576 in
theorem parity {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (γ e : ℝ) :
    let g := ContactGraph.cycle m
    let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
    let marks := markVector [root, root]
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    exposureG L β g root marks (fun _ A _ _ =>
      if cutoffWeight L β g γ A = 0 then 1 else 0) ≤ e →
    boundaryError L β g root marks γ ≤ e →
    ∀ Λ ≥ (1 : ℝ),
    ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
        (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
      let cap := fun A => min (Φ A) (Λ * Z A ^ 2)
      let F : LabelledTest g marks := fun _ A _ _ =>
        ENNReal.ofReal (cap (A root) / Z (A root) ^ 2)
      let S := closingCycleFunctional L β (2 * m) (fun A => ENNReal.ofReal (cap A))
      let Ie := exposureIe L β g root marks F
      S < ⊤ ∧ S.toReal / cycleUnitU L β (2 * m) ≤ Ie + 2 * Λ * e := by
  intro g root marks Z hsm hbdry Λ hΛ Φ hΦ cap F S Ie
  have hseq : Sequential L β := by
    intro n U r hr f hf hfm
    exact (@increasing_distinct_cluster_comparison L β hb n ((U : Set Auxiliary576.Site)ᶜ) r hr).1
      (fun S => f (fun i => (S i).1)) (hf.comp fun _ _ h i => (h i).1)
      (hfm.comp (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)))
  let f : Tuple m → ℝ≥0∞ := fun A => F (fun _ _ => false) A (fun _ => (0, 0)) (fun _ _ => 0)
  let t := cutoffWeight L β g γ
  let b (A : Tuple m) := ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
  let d (A : Tuple m) := ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))
  let small (A : Tuple m) : ℝ≥0∞ := if t A = 0 then 1 else 0
  let G := raw (m := m) L β genuineLaw (fun ω _ _ => ω none)
  let J := raw (m := m) L β (Auxiliary164.joLaw g) (Auxiliary164.joEta g)
  let I := raw (m := m) L β lawI (fun ω _ i => ω (some i))
  let E := raw (m := m) L β lawIe (fun ω _ i => ω (some i))
  let u := exposureUnit L β g marks
  let n (x : ℝ≥0∞) := x.toReal / u
  let fc (A : Tuple m) := t A * f A
  let fb (A : Tuple m) := fc A * d A
  have hΛ' : 0 ≤ Λ := zero_le_one.trans hΛ
  have hf (A : Tuple m) : f A ≤ ENNReal.ofReal Λ := by
    apply ENNReal.ofReal_le_ofReal
    by_cases hZ : Z (A root) ^ 2 = 0
    · simp [hZ, hΛ']
    · exact (div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hZ))).2 (min_le_right _ _)
  have hb1 A : b A ≤ 1 := ENNReal.ofReal_le_one.mpr (Auxiliary164.tilt_le_one L β g A)
  have hd1 A : d A ≤ 1 := ENNReal.ofReal_le_one.mpr
    (sub_le_self _ (Real.exp_nonneg _))
  have ht1 A := Auxiliary164.cutoffWeight_le_one L β g γ A
  have hfc A : fc A ≤ ENNReal.ofReal Λ := (mul_le_of_le_one_left' (ht1 A)).trans (hf A)
  have hfb A : fb A ≤ ENNReal.ofReal Λ := (mul_le_of_le_one_right' (hd1 A)).trans (hfc A)
  have hcoef : Monotone (coefficient fc) := by
    have hroot := root_phi_mono L β Φ hΦ
    have hsq := root_phi_mono L β (fun A => Z A ^ 2) (Or.inl rfl)
    refine coefficient_mono hb cap ?_ t (cutoff_mono hb γ)
    have h' := hroot.min (fun A B h => mul_le_mul_of_nonneg_left (hsq h) hΛ')
    intro A B hAB
    simp only [cap, ← min_div_div_right (by positivity : 0 ≤ (A.card : ℝ)),
      ← min_div_div_right (by positivity : 0 ≤ (B.card : ℝ)), mul_div_assoc]
    exact h' hAB
  have hGfin := genuine_finite (m := m) hb
  have hJfin := Auxiliary164.jo_finite hb g (.inl ⟨m, rfl⟩) root marks (fun _ _ _ _ => 1) (by simp)
  have eG (q) (hq : ∀ A, q A ≤ ENNReal.ofReal Λ) : G q < ⊤ :=
    (raw_le_scaled (m := m) hb _ meas_genuine _ q (fun _ => 1) Λ hΛ' (by simpa using hq) hGfin).1
  have eJ (q) (hq : ∀ A, q A ≤ ENNReal.ofReal Λ) : J q < ⊤ :=
    (raw_le_scaled (m := m) hb _ meas_jo _ q (fun _ => 1) Λ hΛ' (by simpa using hq) hJfin).1
  have eE : E f < ⊤ :=
    (raw_le_scaled (m := m) hb _ (meas_separate _) _ f (fun _ => 1) Λ hΛ'
      (by simpa using hf) (neighbours_finite (m := m) hb)).1
  have hn := fun {x y : ℝ≥0∞} (hy : y < ⊤) (h : x ≤ y) =>
    div_le_div_of_nonneg_right (ENNReal.toReal_mono hy.ne h) (Auxiliary164.exposureUnit_nonneg hb g marks)
  have hGJ : n (G fc) ≤ n (J fc) := hn (eJ fc hfc) (genuine_le_jo hb hseq fc hcoef)
  have hIE : n (I fc) ≤ Ie := by
    rw [show Ie = n (E f) from expIe_eq L β f]
    exact hn eE ((alternating_le_neighbours hb hseq fc hcoef).trans
      (Auxiliary164.exposure_mono L β g root _ _ marks _ _ fun _ A _ _ => mul_le_of_le_one_left' (ht1 A)))
  have hpar : n (I fc) = n (J (fun A => fc A * b A)) := by
    change (I fc).toReal / u = _
    rw [show (I fc).toReal / u = _ from (expI_eq L β fc).symm]
    exact (labelled_parity_exchange L β hb g (.inl ⟨m, rfl⟩) root marks
      (fun _ A _ _ => fc A) (by intros; rfl)).1
  have hJsplit : n (J fc) = n (J (fun A => fc A * b A)) + n (J fb) := by
    have he A : b A + d A = 1 := by
      change ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A)) +
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A))) = 1
      have hex := Auxiliary164.tilt_le_one L β g A
      rw [neg_mul] at hex ⊢
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (sub_nonneg.mpr hex), add_sub_cancel,
        ENNReal.ofReal_one]
    have h := raw_split L β (Auxiliary164.joLaw g) meas_jo (Auxiliary164.joEta g) fc b d he
    change J fc = J (fun A => fc A * b A) + J fb at h
    change (J fc).toReal / u = (J (fun A => fc A * b A)).toReal / u + (J fb).toReal / u
    rw [h, ENNReal.toReal_add (eJ _ (fun A => (mul_le_of_le_one_right' (hb1 A)).trans (hfc A))).ne
      (eJ _ hfb).ne, add_div]
  have hmain : n (G fc) ≤ Ie + n (J fb) := by
    rw [← hpar] at hJsplit
    exact hGJ.trans (hJsplit.le.trans (add_le_add_left hIE _))
  rw [show S = G f from closing_raw hb cap]
  refine ⟨eG _ hf, ?_⟩
  rw [← unit_eq (m := m) L β]
  have htail := raw_le_scaled (m := m) hb _ meas_genuine _ (fun A => f A * small A) small Λ hΛ'
    (fun A => mul_le_mul_left (hf A) _) (lt_of_le_of_lt
      (Auxiliary164.exposure_mono L β g root _ _ marks _ _ (fun _ A _ _ => by
        dsimp only [small]; split_ifs <;> simp)) hGfin)
  have hbd := raw_le_scaled (m := m) hb _ meas_jo _ fb (fun A => t A * d A) Λ hΛ'
    (fun A => by
      dsimp only [fb, fc]
      rw [mul_comm (t A) (f A)]
      simpa only [mul_assoc] using mul_le_mul_left (hf A) (t A * d A))
    (lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ marks _ _ (fun _ A _ _ =>
      mul_le_one' (ht1 A) (hd1 A))) hJfin)
  have hGsplit : n (G f) = n (G fc) + n (G (fun A => f A * small A)) := by
    have he A : t A + small A = 1 := by
      by_cases h : ∀ i, flowLambda L β ^ γ ≤ Z (A i)
      · have ht : t A = 1 := by
          unfold t cutoffWeight
          exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
        simp [small, ht]
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have ht : t A = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.not_ge, Z])
        simp [small, ht]
    have h := raw_split L β genuineLaw meas_genuine (fun ω _ _ => ω none) f t small he
    have heq : G f = G fc + G (fun A => f A * small A) := by
      simpa only [G, fc, mul_comm] using h
    change (G f).toReal / u = (G fc).toReal / u + (G (fun A => f A * small A)).toReal / u
    rw [heq, ENNReal.toReal_add (eG fc hfc).ne htail.1.ne, add_div]
  change n (G f) ≤ Ie + 2 * Λ * e
  rw [hGsplit]
  have h1 : n (G (fun A => f A * small A)) ≤ Λ * e :=
    htail.2.trans (mul_le_mul_of_nonneg_left hsm hΛ')
  have h2 : n (J fb) ≤ Λ * e := by
    apply hbd.2.trans (mul_le_mul_of_nonneg_left ?_ hΛ')
    exact hbdry
  linarith only [hmain, h1, h2]

open Auxiliary2987.ClosingCycleWithShapeWeightBound in
theorem combine {m L : ℕ} [NeZero m] {β : ℝ≥0} {j d c C₁ C₂ Ct : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hj : 0 < j) (hj' : j ≤ 1)
    (hG : 0 < flowG L β) (hLam : 0 < flowLambda L β)
    (hd : 0 < d) (hdt : 4 * d ≤ 0.000002) (hdc : 4 * d ≤ c)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCt : 0 < Ct) (γ : ℝ) :
    let g := ContactGraph.cycle m
    let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
    let marks := markVector [root, root]
    let Z := fun A : Finset Site => normalizedVolume L β A
    exposureG L β g root marks (fun _ A _ _ =>
      if cutoffWeight L β g γ A = 0 then 1 else 0) ≤ C₂ * j ^ c →
    boundaryError L β g root marks γ ≤ C₂ * j ^ c →
    (∀ x ∈ ({Z, shapeSpread L β} : Set (Finset Site → ℝ)),
      closingCycleFunctional L β (2 * m) (fun A => ENNReal.ofReal (Z A ^ 2 * x A ^ 2)) /
        ENNReal.ofReal (cycleUnitU L β (2 * m)) ≤ ENNReal.ofReal (Ct * j ^ (-d))) →
    ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
        (fun A => Z A ^ 2 * shapeSpread L β A)} : Set (Finset Site → ℝ)),
      let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
      let S := closingCycleFunctional L β (2 * m) (fun A => ENNReal.ofReal (Φ A))
      (∀ Λ ≥ (1 : ℝ),
        let F : LabelledTest g marks := fun _ A _ _ =>
          ENNReal.ofReal (min (Φ (A root)) (Λ * Z (A root) ^ 2) / Z (A root) ^ 2)
        exposureIe L β g root marks F ≤
          2 * E.toReal * cycleConst (2 * m - 3) + C₁ * Λ * j ^ (0.000002 : ℝ)) →
      S < ⊤ ∧ S.toReal / cycleUnitU L β (2 * m) ≤
        2 * E.toReal * cycleConst (2 * m - 3) + (C₁ + Ct + 2 * C₂) * j ^ d := by
  intro g root marks Z hsm hbd htail Φ hΦ V S htr
  let Λ := j ^ (-(2 * d))
  have hΛ : 1 ≤ Λ := by
    rw [← Real.rpow_zero j]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj' (by linarith only [hd])
  have hU : 0 < cycleUnitU L β (2 * m) := by
    have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
    unfold cycleUnitU
    positivity
  obtain ⟨hcapfin, hpar⟩ := parity (m := m) hb γ _ hsm hbd Λ hΛ Φ hΦ
  obtain ⟨x, hx, hdiff⟩ := split_shape (Z := Z) (S := shapeSpread L β) hΦ hΛ
    (fun A => ⟨min_eq_left (le_mul_of_one_le_left (sq_nonneg _) hΛ),
      fun _ _ => cap_tail_bound hΛ⟩)
  obtain ⟨hfin, hmass⟩ := remove_cap hb hU (inv_nonneg.mpr (zero_le_one.trans hΛ))
    (mul_nonneg hCt.le (Real.rpow_nonneg hj.le _)) Φ
    (fun A => min (Φ A) (Λ * Z A ^ 2)) (fun A => Z A ^ 2 * x A ^ 2)
    hdiff hcapfin (htail x hx)
  have hbal := balance hj hj' hd hdt hC₁ (htr Λ hΛ) hmass
  have herr := cap_error hj hj' hd hdc hC₂
  refine ⟨hfin, ?_⟩
  dsimp only [Λ] at hpar
  linarith only [hpar, hbal, herr]

end Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory
end Z6
