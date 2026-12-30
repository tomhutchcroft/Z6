module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec2
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux2
public import Z6.Defs.Sec7
import Z6.Assembly.SpatialMomentFlow
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Weighted spatial moment sums -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary583

theorem pow_one_add_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + t ^ m) := le_mul_of_one_le_right (by positivity)
          (by have := pow_nonneg ht m; linarith)
  · calc (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * t ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + t ^ m) := by gcongr; linarith

theorem weight_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (C1 : ℝ)
    (hmom : twoPointMoment L β (2 * j) + sigmaMoment L β (2 * j) ≤
      C1 * corrLength L β ^ (2 * j)) (hξ : 0 < corrLength L β) :
    Summable (fun x => (twoPoint L β x).toReal *
      (1 + ‖latticeEuclid x‖ / corrLength L β) ^ (2 * j)) ∧
    Summable (fun x => sigmaLaw L β x *
      (1 + ‖latticeEuclid x‖ / corrLength L β) ^ (2 * j)) ∧
    (∑' x, (twoPoint L β x).toReal * (1 + ‖latticeEuclid x‖ / corrLength L β) ^ (2 * j)) ≤
      2 ^ (2 * j) * (1 + C1) * chiReal L β ∧
    (∑' x, sigmaLaw L β x * (1 + ‖latticeEuclid x‖ / corrLength L β) ^ (2 * j)) ≤
      2 ^ (2 * j) * (1 + C1) := by
  set ξ := corrLength L β with hξdef
  set m := 2 * j with hm
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hG : 0 ≤ flowG L β := (Auxiliary243.flowG_pos hL hβ).le
  obtain ⟨hμm, hσm, -⟩ := spatial_moment_flow hL hβ0 hβ m
  obtain ⟨hμ0, hσ0, -, hflow0, -⟩ := spatial_moment_flow hL hβ0 hβ 0
  have hμ : Summable (normalizedTwoPoint L β) := summable_normalizedTwoPoint hβ
  have hμnn : ∀ z, 0 ≤ normalizedTwoPoint L β z := fun z =>
    div_nonneg ENNReal.toReal_nonneg hχ.le
  have hσnn : ∀ z, 0 ≤ sigmaLaw L β z := Auxiliary383.sigmaLaw_nonneg' L β hG
  have hτ : ∀ z, (twoPoint L β z).toReal = chiReal L β * normalizedTwoPoint L β z := fun z => by
    unfold normalizedTwoPoint; field_simp
  have hMnn : 0 ≤ twoPointMoment L β m := tsum_nonneg fun z => by
    have := hμnn z; positivity
  have hSnn : 0 ≤ sigmaMoment L β m := tsum_nonneg fun z => by
    have := hσnn z; positivity
  have hMle : twoPointMoment L β m / ξ ^ m ≤ C1 := by
    rw [div_le_iff₀ (pow_pos hξ m)]; linarith
  have hSle : sigmaMoment L β m / ξ ^ m ≤ C1 := by
    rw [div_le_iff₀ (pow_pos hξ m)]; linarith
  have hw : ∀ z, (1 + ‖latticeEuclid z‖ / ξ) ^ m ≤
      2 ^ m * (1 + ‖latticeEuclid z‖ ^ m / ξ ^ m) := fun z => by
    have := pow_one_add_le m (div_nonneg (norm_nonneg (latticeEuclid z)) hξ.le)
    rwa [div_pow] at this
  have hσ0' : Summable (sigmaLaw L β) := by simpa using hσ0
  have hμ0' : Summable (normalizedTwoPoint L β) := by simpa using hμ0
  have hAτ : Summable (fun z => chiReal L β * (2 ^ m * (normalizedTwoPoint L β z +
      (‖latticeEuclid z‖ ^ m * normalizedTwoPoint L β z) / ξ ^ m))) :=
    ((hμ.add (hμm.div_const (ξ ^ m))).mul_left (2 ^ m)).mul_left _
  have hAσ : Summable (fun z => 2 ^ m * (sigmaLaw L β z +
      (‖latticeEuclid z‖ ^ m * sigmaLaw L β z) / ξ ^ m)) :=
    (hσ0'.add (hσm.div_const (ξ ^ m))).mul_left (2 ^ m)
  have hτle : ∀ z, (twoPoint L β z).toReal * (1 + ‖latticeEuclid z‖ / ξ) ^ m ≤
      chiReal L β * (2 ^ m * (normalizedTwoPoint L β z +
        (‖latticeEuclid z‖ ^ m * normalizedTwoPoint L β z) / ξ ^ m)) := fun z => by
    rw [hτ z]
    have h := hw z
    have h2 : (1 + ‖latticeEuclid z‖ ^ m / ξ ^ m) * normalizedTwoPoint L β z =
        normalizedTwoPoint L β z + (‖latticeEuclid z‖ ^ m * normalizedTwoPoint L β z) / ξ ^ m := by
      ring
    calc chiReal L β * normalizedTwoPoint L β z * (1 + ‖latticeEuclid z‖ / ξ) ^ m
        ≤ chiReal L β * normalizedTwoPoint L β z *
          (2 ^ m * (1 + ‖latticeEuclid z‖ ^ m / ξ ^ m)) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hχ.le (hμnn z))
      _ = _ := by rw [← h2]; ring
  have hσle : ∀ z, sigmaLaw L β z * (1 + ‖latticeEuclid z‖ / ξ) ^ m ≤
      2 ^ m * (sigmaLaw L β z + (‖latticeEuclid z‖ ^ m * sigmaLaw L β z) / ξ ^ m) := fun z => by
    have h := hw z
    calc sigmaLaw L β z * (1 + ‖latticeEuclid z‖ / ξ) ^ m
        ≤ sigmaLaw L β z * (2 ^ m * (1 + ‖latticeEuclid z‖ ^ m / ξ ^ m)) :=
          mul_le_mul_of_nonneg_left h (hσnn z)
      _ = _ := by ring
  have hpos : ∀ z, 0 ≤ (1 + ‖latticeEuclid z‖ / ξ) ^ m := fun z => by positivity
  have s1 : Summable (fun x => (twoPoint L β x).toReal * (1 + ‖latticeEuclid x‖ / ξ) ^ m) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg ENNReal.toReal_nonneg (hpos z)) hτle hAτ
  have s2 : Summable (fun x => sigmaLaw L β x * (1 + ‖latticeEuclid x‖ / ξ) ^ m) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (hσnn z) (hpos z)) hσle hAσ
  refine ⟨s1, s2, ?_, ?_⟩
  · calc _ ≤ ∑' z, chiReal L β * (2 ^ m * (normalizedTwoPoint L β z +
          (‖latticeEuclid z‖ ^ m * normalizedTwoPoint L β z) / ξ ^ m)) :=
          Summable.tsum_le_tsum hτle s1 hAτ
      _ = chiReal L β * (2 ^ m * (1 + twoPointMoment L β m / ξ ^ m)) := by
          rw [tsum_mul_left, tsum_mul_left, hμ.tsum_add (hμm.div_const _), tsum_div_const,
            tsum_normalizedTwoPoint hβ]
          rfl
      _ ≤ chiReal L β * (2 ^ m * (1 + C1)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ ∑' z, 2 ^ m * (sigmaLaw L β z +
          (‖latticeEuclid z‖ ^ m * sigmaLaw L β z) / ξ ^ m) :=
          Summable.tsum_le_tsum hσle s2 hAσ
      _ = 2 ^ m * (sigmaMoment L β 0 + sigmaMoment L β m / ξ ^ m) := by
          rw [tsum_mul_left, hσ0'.tsum_add (hσm.div_const _), tsum_div_const]
          simp [sigmaMoment]
      _ = 2 ^ m * (1 + sigmaMoment L β m / ξ ^ m) := by
          rw [Auxiliary383.sigmaMoment_zero hβ0 hβ hflow0]
      _ ≤ 2 ^ m * (1 + C1) := by gcongr

theorem latticeEuclid_add (x y : Site) : latticeEuclid (x + y) = latticeEuclid x + latticeEuclid y := by
  ext i
  simp [latticeEuclid]

theorem latticeEuclid_neg (x : Site) : latticeEuclid (-x) = -latticeEuclid x := by
  ext i
  simp [latticeEuclid]

theorem weight_submul (j : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x y : Site) :
    (1 + ‖latticeEuclid (x + y)‖ / ξ) ^ (2 * j) ≤
      (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j) * (1 + ‖latticeEuclid y‖ / ξ) ^ (2 * j) := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h1 : ‖latticeEuclid (x + y)‖ ≤ ‖latticeEuclid x‖ + ‖latticeEuclid y‖ := by
    rw [latticeEuclid_add]; exact norm_add_le _ _
  have h2 : ‖latticeEuclid (x + y)‖ / ξ ≤ ‖latticeEuclid x‖ / ξ + ‖latticeEuclid y‖ / ξ := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h1 hξ
  have h3 : 0 ≤ ‖latticeEuclid x‖ / ξ * (‖latticeEuclid y‖ / ξ) := by positivity
  nlinarith

theorem weight_neg (j : ℕ) (ξ : ℝ) (z : Site) :
    (1 + ‖latticeEuclid (-z)‖ / ξ) ^ (2 * j) = (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) := by
  rw [latticeEuclid_neg, norm_neg]

theorem weight_le_four (j : ℕ) {ξ : ℝ} (hξ : 0 < ξ) {z : Site} (hz : ‖latticeEuclid z‖ ≤ ξ) :
    (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) ≤ (4 : ℝ) ^ j := by
  have h : 1 + ‖latticeEuclid z‖ / ξ ≤ 2 := by
    have : ‖latticeEuclid z‖ / ξ ≤ 1 := (div_le_one hξ).mpr hz
    linarith
  calc (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) ≤ 2 ^ (2 * j) :=
        pow_le_pow_left₀ (by positivity) h _
    _ = 4 ^ j := by rw [pow_mul]; norm_num

theorem corrLength_pos_of_range {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (h : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) :
    0 < corrLength L β := by
  have h1 := h _ (Foundations.interaction_single_pos hL)
  have h2 : 0 < ‖latticeEuclid (Pi.single 0 1 : Site)‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 0) h0
    simp [latticeEuclid] at this
  linarith

theorem inner_eq_two (L : ℕ) (A F : Set Site) (k : Site → Site → ℝ≥0∞) :
    ∑' (_b : A) (x : A) (c : F) (y : F),
        ENNReal.ofReal (interaction L (c.val - x.val)) * k c.val y.val =
      (A.encard : ℝ≥0∞) * ∑' (u : A) (x : F), ENNReal.ofReal (interaction L (x.val - u.val)) *
        ∑' (v : F), k x.val v.val := by
  rw [ENNReal.tsum_set_const]
  congr 1
  refine tsum_congr fun u => tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]

theorem switchingFactor_nonneg (L : ℕ) (β : ℝ≥0) : 0 ≤ switchingFactor L β := by
  unfold switchingFactor
  have hJ : 0 ≤ entryJ L := by unfold entryJ; positivity
  have : 1 ≤ Real.exp (β * entryJ L) := Real.one_le_exp (by positivity)
  exact div_nonneg hJ (by linarith)

theorem clockScale_nonneg {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) :
    0 ≤ clockScale L β := by
  unfold clockScale
  exact div_nonneg (mul_nonneg hG.le hχ.le) (switchingFactor_nonneg L β)

theorem pivot_numerator_eq (L : ℕ) (β : ℝ≥0) (p : ℕ) (hcs : 0 ≤ clockScale L β) :
    (fun (ω : Bond → Bool) (A : Set Site) =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) *
          ∑' u : A, ∑' x : (B : Set Site),
            ENNReal.ofReal (interaction L (x.1 - u.1)) *
              ∑' v : (B : Set Site),
                (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / clockScale L β)) ^ (p : ℝ)) =
    (fun ω A => numQ L (fun ω _ _ c y =>
      ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ω A) := by
  funext ω A
  unfold numQ
  refine tsum_congr fun B => ?_
  rw [(inner_eq_two L A B.val (fun x v =>
    ENNReal.ofReal (((pivotalDist ω x v : ℝ) / clockScale L β) ^ p)))]
  congr 1
  refine tsum_congr fun u => tsum_congr fun x => ?_
  congr 1
  refine tsum_congr fun v => ?_
  rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) hcs)]

theorem QF_weight_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (wf : Site → ℝ) (hw0 : ∀ z, 0 ≤ wf z)
    (hsum : Summable (fun z => (twoPoint L β z).toReal * wf z)) (K : ℝ)
    (hS : (∑' z, (twoPoint L β z).toReal * wf z) ≤ K * chiReal L β)
    (hG : 0 < flowG L β) :
    rootBracket L β (fun ω A => numQ L (fun _ _ _ c y => ENNReal.ofReal (wf (y - c))) ω A) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal (K / flowG L β) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have h1 := rootBracket_weight_le hL hβ (fun z => ENNReal.ofReal (wf z))
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hT : (∑' z, twoPoint L β z * ENNReal.ofReal (wf z)) =
      ENNReal.ofReal (∑' z, (twoPoint L β z).toReal * wf z) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg ENNReal.toReal_nonneg (hw0 z)) hsum]
    refine tsum_congr fun z => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (twoPoint_ne_top L β z)]
  rw [hsusc, hT] at h1
  have hK : 0 ≤ K := by
    have : 0 ≤ ∑' z, (twoPoint L β z).toReal * wf z :=
      tsum_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg (hw0 z)
    nlinarith
  calc _ ≤ (ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (∑' z, (twoPoint L β z).toReal * wf z)) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by gcongr
    _ = ENNReal.ofReal ((chiReal L β * ∑' z, (twoPoint L β z).toReal * wf z) /
          (flowG L β * chiReal L β ^ 2)) := by
        rw [← ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_div_of_pos (by positivity)]
    _ ≤ ENNReal.ofReal (K / flowG L β) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_div_iff₀ (by positivity) hG]
        have : chiReal L β * ∑' z, (twoPoint L β z).toReal * wf z ≤ chiReal L β * (K * chiReal L β) :=
          mul_le_mul_of_nonneg_left hS hχ.le
        nlinarith [mul_pos hG hχ]
