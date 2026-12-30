module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ClockStoppedBridgeDiscrepancyLowerBoundAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime

/-!
# Stopped lower bound for the bridge discrepancy

The polynomial coefficients and the one-sided remainder are integrated against the same
bridge-count law. The comparison profile is obtained by summing a finite geometric series.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Topology

namespace Z6
namespace Auxiliary712

private theorem radial_mem : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold clockRadialMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

private theorem radial_mass : clockRadialMeasure Set.univ = 1 := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [clockHProfile, clockRadialKernel, integral_const, Measure.real] using clockHProfile_zero

private theorem small_mass {a : ℝ} (ha : 0 < a) :
    clockRadialMeasure.real (Set.Ioc 0 a) ≤ 3 * a := by
  let m := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hle : clockRadialMeasure (Set.Ioc 0 a) ≤ ENNReal.ofReal (3 * a) := by
    rw [clockRadialMeasure, withDensity_apply _ measurableSet_Ioc]
    calc
      _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) a, ENNReal.ofReal 3 ∂m := by
        apply lintegral_mono_ae
        have hi : ∀ᵐ r ∂m, r ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
        filter_upwards [ae_restrict_of_ae hi] with r hr
        apply ENNReal.ofReal_le_ofReal
        nlinarith [hr.1, hr.2]
      _ ≤ ENNReal.ofReal 3 * volume (Set.Ioc (0 : ℝ) a) := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (Measure.restrict_le_self _) _
      _ = _ := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

-- Split at a = 1/√z. On the small interval use the density bound, and
-- on the rest use the extra factor r in the denominator.
private theorem kernel_bound {a z : ℝ} (ha : 0 < a) (hz : 1 ≤ z) (haz : a * (z * a) = 1) :
    Integrable (clockRadialKernel z) clockRadialMeasure ∧
      (∫ r, clockRadialKernel z r ∂clockRadialMeasure) ≤ 4 * a := by
  let : IsProbabilityMeasure clockRadialMeasure := ⟨radial_mass⟩
  have hz0 := zero_le_one.trans hz
  have hi : Integrable (clockRadialKernel z) clockRadialMeasure := by
    refine (integrable_const (1 : ℝ)).mono_nonneg ?_ ?_ ?_
    · unfold clockRadialKernel
      simp only [RCLike.ofReal_real_eq_id]
      exact (show Measurable fun r : ℝ => (1 + z * r)⁻¹ by fun_prop).aestronglyMeasurable
    · filter_upwards [radial_mem] with r hr
      simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
      have := hr.1
      positivity
    · filter_upwards [radial_mem] with r hr
      simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hz0 hr.1.le))
  refine ⟨hi, ?_⟩
  have hind : Integrable ((Set.Ioc (0 : ℝ) a).indicator (1 : ℝ → ℝ)) clockRadialMeasure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  calc
    _ ≤ ∫ r, ((Set.Ioc (0 : ℝ) a).indicator (1 : ℝ → ℝ) r + a) ∂clockRadialMeasure := by
      apply integral_mono_ae hi (hind.add (integrable_const a))
      filter_upwards [radial_mem] with r hr
      simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
      rw [Pi.add_apply]
      by_cases h : r ≤ a
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioc 0 a from ⟨hr.1,h⟩), Pi.one_apply]
        exact (inv_le_one_of_one_le₀ (le_add_of_nonneg_right
          (mul_nonneg hz0 hr.1.le))).trans (le_add_of_nonneg_right ha.le)
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ioc 0 a from fun h' => h h'.2), zero_add]
        have hr0 := hr.1
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        exact haz.ge.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (le_of_not_ge h) hz0).trans (le_add_of_nonneg_left zero_le_one)) ha.le)
    _ ≤ 4 * a := by
      rw [integral_add hind (integrable_const a), integral_indicator_one measurableSet_Ioc,
        integral_const, probReal_univ, one_smul]
      linarith [small_mass ha]

private theorem integrate_cut {X : Type} [MeasurableSpace X] {μ : Measure X} {q : ℕ} {z : ℝ}
    {f R : X → ℝ} {p : ℕ → X → ℝ} (hR : Integrable R μ)
    (hp : ∀ i ∈ Finset.Ico 1 q, Integrable (p i) μ)
    (h : ∀ᵐ x ∂μ, f x = -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * p i x) - z ^ q * R x) :
    (∫ x, f x ∂μ) = -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * ∫ x, p i x ∂μ) -
      z ^ q * ∫ x, R x ∂μ := by
  have hi : ∀ i ∈ Finset.Ico 1 q, Integrable (fun x => (-z) ^ i * p i x) μ :=
    fun i hi => (hp i hi).const_mul _
  rw [integral_congr_ae h, integral_sub (f := fun x => -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * p i x))
    (integrable_finsetSum _ hi).neg (hR.const_mul _),
    integral_neg, integral_finsetSum _ hi]
  simp only [integral_const_mul]

private theorem radial_cut {q : ℕ} (hq : IsClockCutOrder q) {z : ℝ} (hz : 1 ≤ z)
    (hK : Integrable (clockRadialKernel z) clockRadialMeasure)
    (hR : Integrable (fun r => r ^ q * clockRadialKernel z r) clockRadialMeasure)
    (hp : ∀ i ∈ Finset.Ico 1 q, Integrable (fun r : ℝ => r ^ i) clockRadialMeasure) :
    1 - (∫ r, clockRadialKernel z r ∂clockRadialMeasure) =
      -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * ∫ r, r ^ i ∂clockRadialMeasure) -
        z ^ q * ∫ r, r ^ q * clockRadialKernel z r ∂clockRadialMeasure := by
  let : IsProbabilityMeasure clockRadialMeasure := ⟨radial_mass⟩
  rw [← integral_const (μ := clockRadialMeasure) (1 : ℝ) |>.trans
    (show clockRadialMeasure.real Set.univ • (1 : ℝ) = 1 by simp),
    ← integral_sub (integrable_const _) hK]
  apply integrate_cut hR hp
  filter_upwards [radial_mem] with r hr
  have hlow := hq.2.2
  have hg := geom_sum_Ico_mul_neg (-z * r) (show 1 ≤ q by omega)
  simp only [mul_pow, pow_one, hq.1.neg_pow] at hg
  have hd : 0 < 1 + z * r := by have := hr.1; positivity
  simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
  field_simp
  linarith only [hg]

private theorem error_power {l κ c : ℝ} {q : ℕ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hc : κ * (2 * q + 1) ≤ c) :
    (l ^ (-(2 * κ))) ^ q * l ^ c ≤ l ^ κ := by
  rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl]
  apply Real.rpow_le_rpow_of_exponent_ge hl hl1
  linarith

private theorem compare_cuts {l κ c d A B z H K R S : ℝ} {q : ℕ} {p m : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hz : 1 ≤ z)
    (hPc : z ^ q * l ^ c ≤ l ^ κ) (hRd : z ^ q * l ^ d ≤ l ^ κ)
    (hK : K ≤ 4 * l ^ κ)
    (hH : -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * p i) - z ^ q * R ≤ H)
    (hM : 1 - K = -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * m i) - z ^ q * S)
    (hp : ∀ i ∈ Finset.Ico 1 q, |p i - m i| ≤ A * l ^ c)
    (hR : R ≤ S + B * l ^ d) :
    -(4 + (Finset.Ico 1 q).card * A + B) * l ^ κ ≤ H - 1 := by
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have he : (∑ i ∈ Finset.Ico 1 q, (-z) ^ i * p i) -
      (∑ i ∈ Finset.Ico 1 q, (-z) ^ i * m i) ≤ (Finset.Ico 1 q).card * (A * l ^ κ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ Finset.Ico 1 q, A * l ^ κ := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hz0]
        calc
          _ ≤ z ^ q * (A * l ^ c) := mul_le_mul
            (pow_le_pow_right₀ hz (Finset.mem_Ico.mp hi).2.le) (hp i hi)
              (abs_nonneg _) (by positivity)
          _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hPc hA.le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hr : z ^ q * R ≤ z ^ q * S + B * l ^ κ := by
    refine (mul_le_mul_of_nonneg_left hR (pow_nonneg hz0 q)).trans ?_
    rw [mul_add, mul_left_comm _ B]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hRd hB.le) _
  linarith only [he, hr, hM, hH, hK]

private theorem test_bounds {n z : ℝ} (hn : 0 < n) (hz : 1 ≤ z) (hzn : z ≤ n) (N : ℕ) :
    0 ≤ clockTest n z N ∧ clockTest n z N ≤ 1 := by
  have h0 : 0 ≤ 1 - z / n := sub_nonneg.mpr ((div_le_one hn).mpr hzn)
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 (sub_le_self _ (by positivity))⟩

private theorem integrate_mass {O : (ℕ → ℝ≥0∞) → ℝ≥0∞} {μ : Measure ℕ}
    (he : ∀ f : ℕ → ℝ≥0∞, O f = ∫⁻ N, f N ∂μ)
    {f : ℕ → ℝ} (hf : ∀ N, 0 ≤ f N) (ht : O (fun N => ENNReal.ofReal (f N)) < ⊤) :
    Integrable f μ ∧ (∫ N, f N ∂μ) = (O fun N => ENNReal.ofReal (f N)).toReal := by
  rw [he] at ht ⊢
  have h0 : 0 ≤ᵐ[μ] f := ae_of_all _ hf
  have hm := (measurable_of_countable f).aestronglyMeasurable (μ := μ)
  exact ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).mpr ht⟩, integral_eq_lintegral_of_nonneg_ae h0 hm⟩

private theorem bridge_comparison {q : ℕ} (hq : IsClockCutOrder q)
    {l κ c d A B z n : ℝ} (hA : 0 < A) (hB : 0 < B) (hl : 0 < l) (hn : 0 < n)
    (hz : 1 ≤ z) (hzn : z ≤ n) (haz : l ^ κ * (z * l ^ κ) = 1)
    (hPc : z ^ q * l ^ c ≤ l ^ κ) (hRd : z ^ q * l ^ d ≤ l ^ κ)
    {O : (ℕ → ℝ≥0∞) → ℝ≥0∞} {μ : Measure ℕ} (he : ∀ f : ℕ → ℝ≥0∞, O f = ∫⁻ N, f N ∂μ)
    {H : ℝ≥0∞} (hH : H < ⊤) (hcl : O (fun N => ENNReal.ofReal (1 - clockTest n z N)) ≤ H)
    {R : ℕ → ℝ} (hR0 : ∀ N, 0 ≤ R N)
    (hcut : ∀ N, 1 - clockTest n z N =
        -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) - z ^ q * R N)
    (hp : ∀ i ∈ Finset.Ico 1 q,
      let mass := O fun N => ENNReal.ofReal ((n ^ i)⁻¹) * (N.choose i : ℝ≥0∞)
      mass < ⊤ ∧ Integrable (fun r : ℝ => r ^ i) clockRadialMeasure ∧
      |mass.toReal - (∫ r, r ^ i ∂clockRadialMeasure)| ≤ A * l ^ c)
    (hr : O (fun N => ENNReal.ofReal (R N)) < ⊤)
    (hm : Integrable (fun r => r ^ q * clockRadialKernel z r) clockRadialMeasure)
    (hR : (O (fun N => ENNReal.ofReal (R N))).toReal ≤
      (∫ r, r ^ q * clockRadialKernel z r ∂clockRadialMeasure) + B * l ^ d) :
    -(4 + (Finset.Ico 1 q).card * A + B) * l ^ κ ≤ H.toReal - 1 := by
  let p (i N : ℕ) := (n ^ i)⁻¹ * (N.choose i : ℝ)
  have hpi (i) (hi : i ∈ Finset.Ico 1 q) :
      Integrable (p i) μ ∧ |(∫ N, p i N ∂μ) - (∫ r, r ^ i ∂clockRadialMeasure)| ≤ A * l ^ c := by
    have eq : (fun N => ENNReal.ofReal (p i N)) =
        fun N => ENNReal.ofReal ((n ^ i)⁻¹) * (N.choose i : ℝ≥0∞) := by
      funext N
      unfold p
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    obtain ⟨hi', he'⟩ := integrate_mass he (f := p i) (fun N => by unfold p; positivity)
      (by rw [eq]; exact (hp i hi).1)
    rw [eq] at he'
    rw [he']
    exact ⟨hi', (hp i hi).2.2⟩
  obtain ⟨hri, hre⟩ := integrate_mass he hR0 hr
  have hcl' := (integrate_mass he (f := fun N => 1 - clockTest n z N)
    (fun N => sub_nonneg.mpr (test_bounds hn hz hzn N).2) (hcl.trans_lt hH)).2.le.trans
      (ENNReal.toReal_mono hH.ne hcl)
  have hc := integrate_cut (q := q) (z := z) (f := fun N => 1 - clockTest n z N)
    (p := p) hri (fun i hi => (hpi i hi).1)
    (ae_of_all _ fun N => by simpa only [p, mul_assoc] using hcut N)
  rw [hc, hre] at hcl'
  obtain ⟨hKi, hK⟩ := kernel_bound (Real.rpow_pos_of_pos hl _) hz haz
  have hrad := radial_cut hq hz hKi hm (fun i hi => (hp i hi).2.1)
  exact compare_cuts (p := fun i => ∫ N, p i N ∂μ)
    (m := fun i => ∫ r, r ^ i ∂clockRadialMeasure) hA hB hz hPc hRd hK hcl' hrad
    (fun i hi => (hpi i hi).2) hR

private theorem choose_test {l κ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hk : 0 < κ) (hk' : κ ≤ 1 / 20) :
    l ^ (-(2 * κ)) ∈ Set.Icc (1 : ℝ) (l ^ (-(1 / 10 : ℝ))) ∧
    l ^ κ * (l ^ (-(2 * κ)) * l ^ κ) = 1 := by
  constructor
  · constructor
    · exact (Real.rpow_zero l).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith))
    · exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)
  · rw [← Real.rpow_add hl, ← Real.rpow_add hl,
      show κ + (-(2 * κ) + κ) = 0 by ring, Real.rpow_zero]

private theorem intensity_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hs : entryS0 L ≤ flowTime L β) : 0 < β := by
  by_contra! h
  have h0 : β = 0 := le_antisymm h zero_le
  rw [h0, NNReal.coe_zero, Auxiliary745.flowTime_zero, entryS0] at hs
  exact (sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL))).not_ge hs

end Auxiliary712

open Auxiliary712

set_option linter.unusedVariables false in
theorem clock_stopped_bridge_discrepancy_lower_bound_of_inputs_v2
    (h_clock_H_mass_dominates_pair_bridge_closure : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : ℝ) (hz : z ∈ Set.Icc 0 (clockScale L β)),
    let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
      {e ∈ pivotalBonds (closeAt U cfg) x y |
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}
    let O (f : ℕ → ℝ≥0∞) :=
      clusterAverage L β (finLift fun U : Finset Site =>
        ∑ b ∈ U, ∑ c ∈ U,
          ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
    0 < clockScale L β ∧ 0 < cycleUnitU L β 2 ∧ clockH L β Set.univ < ⊤ ∧
    O (fun N => ENNReal.ofReal (1 - clockTest (clockScale L β) z N)) ≤ clockH L β Set.univ)
    (h_clock_pair_bridge_polynomial_cycle_coefficients : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let n := clockScale L β
        let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
          {e ∈ pivotalBonds (closeAt U cfg) x y |
            x' ∈ clusterOff U (Function.update cfg e false) x ∧
            y' ∈ clusterOff U (Function.update cfg e false) y}
        let O (f : ℕ → ℝ≥0∞) :=
          clusterAverage L β (finLift fun U : Finset Site =>
            ∑ b ∈ U, ∑ c ∈ U,
              ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
                ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                  (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                    ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
        let R (z : ℝ) (N : ℕ) :=
          (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
            clockTest n z (((Finset.range N).filter fun e =>
              e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)
        0 < n ∧ 0 < cycleUnitU L β 2 ∧
        (∀ (N : ℕ) (z : ℝ),
          1 - clockTest n z N =
            -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) - z ^ q * R z N) ∧
        ∀ (i : ℕ), 1 ≤ i → i < q →
          letI : NeZero (i + 2) := ⟨by omega⟩
          let a := markVector [⟨1, by omega⟩, Fin.last (i + 1)]
          let mass := O (fun N => ENNReal.ofReal ((n ^ i)⁻¹) * (N.choose i : ℝ≥0∞))
          mass < ⊤ ∧ cycleSum L β (i + 2) a < ⊤ ∧
          mass.toReal = normalizedCycleSum L β (i + 2) a ∧
          Integrable (fun r : ℝ => r ^ i) clockRadialMeasure ∧
          |mass.toReal - (∫ r, r ^ i ∂clockRadialMeasure)| ≤ C * flowLambda L β ^ c)
    (h_clock_pair_bridge_remainder_decorated_upper_bound : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let n := clockScale L β
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (1 : ℝ) (lam ^ (-(1 / 10 : ℝ))),
        let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
          {e ∈ pivotalBonds (closeAt U cfg) x y |
            x' ∈ clusterOff U (Function.update cfg e false) x ∧
            y' ∈ clusterOff U (Function.update cfg e false) y}
        let O (f : ℕ → ℝ≥0∞) :=
          clusterAverage L β (finLift fun U : Finset Site =>
            ∑ b ∈ U, ∑ c ∈ U,
              ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
                ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                  (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                    ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
        let R (z : ℝ) (N : ℕ) :=
          (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
            clockTest n z (((Finset.range N).filter fun e =>
              e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)
        let r := 2 * (q / 2 + 1)
        let g := ContactGraph.cycle (q / 2 + 1)
        let index (i : ℕ) (hi : i < r) : Fin g.n := ⟨i, hi⟩
        let low := hq.2.2
        let root := index 1 (by dsimp [r]; omega)
        let j := index 5 (by dsimp [r]; omega)
        let a := markVector [index 2 (by dsimp [r]; omega), index 0 (by dsimp [r]; omega)]
        let test : LabelledTest g a := fun η _ ℓ _ => ENNReal.ofReal (clockTest n z
          (pivotalDist (η j) (ℓ ((finRotate r).symm j)).2 (ℓ j).1))
        let mass := O (fun N => ENNReal.ofReal (R z N))
        let model (u : ℝ) := u ^ q * clockRadialKernel z u
        z ≤ n ∧ 0 < cycleUnitU L β 2 ∧ mass < ⊤ ∧
        mass.toReal = exposureG L β g root a test ∧
        Integrable model clockRadialMeasure ∧
        mass.toReal ≤ (∫ u, model u ∂clockRadialMeasure) + C * lam ^ c)
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_clock_stopped_coupling_power_integral : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (ε : ℝ), 0 < ε → ∀ βs βt : ℝ≥0, βs ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let f : ℝ → ℝ := fun b => flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b)
        IntervalIntegrable f volume (βs : ℝ) (βt : ℝ) ∧
        F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
          (fun b => flowLambda L b ^ ε) ≤ flowLambda L βs ^ ε / (10 * ε))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ κ > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
        -C * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
        (∀ β₀ : ℝ≥0, β₀ ≤ β → flowTime L β₀ = entryS0 L →
          let neg (b : ℝ≥0) := max 0 (-clockDiscrepancyH L b)
          let f (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b) * neg b.toNNReal
          IntervalIntegrable f volume (β₀ : ℝ) (β : ℝ) ∧
          F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) neg ≤
            C * flowLambda L β₀ ^ κ / (10 * κ)) := by
  refine (h_clock_pair_bridge_polynomial_cycle_coefficients
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Cboundary rowLoss rowDecay rowWindow rowPower rowWidth).elim fun tP htP => ?_
  refine (h_clock_pair_bridge_remainder_decorated_upper_bound
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Cboundary rowLoss rowDecay rowWindow rowPower rowWidth).elim fun tR htR => ?_
  refine ⟨min tP tR, lt_min htP.1 htR.1, ?_⟩
  intro τ hτ hτ' earlyCut earlyErr Cfixed
  refine (htP.2 τ hτ (le_min_iff.mp hτ').1 earlyCut earlyErr Cfixed).elim fun c hc => ?_
  refine (htR.2 τ hτ (le_min_iff.mp hτ').2 earlyCut earlyErr Cfixed).elim fun d hd => ?_
  -- Reserve one power κ after paying for z^q in both comparisons.
  let κ := min (1 / 20 : ℝ) (min c d / (2 * (q : ℝ) + 1))
  have hk : 0 < κ := lt_min (by norm_num) (div_pos (lt_min hc.1 hd.1) (by positivity))
  have hk' : κ * (2 * (q : ℝ) + 1) ≤ min c d :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨κ, hk, ?_⟩
  intro Kl h r N Re ae rad th cut CI Cw Cop Cp Cm Cf Ccut Cpair Ctail Cpiv Csrc Ctr Csplit Cenv po hpo
  refine (hc.2 Kl po h r N Re ae rad th cut CI Cw Cop Cp Cm Cf
    Ccut Cpair Ctail Cpiv Csrc Ctr Csplit Cenv hpo).elim fun A hA => hA.2.elim fun LP hpoly => ?_
  refine (hd.2 Kl h r N Re ae rad th cut CI Cw Cop Cp Cm Cf
    Ccut Cpair Ctail Cpiv Csrc Ctr Csplit Cenv po hpo).elim fun B hB => hB.2.elim fun LR hrem => ?_
  -- The scale estimate supplies positivity and differentiability on the closed stop.
  refine (h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁).elim fun _ h => h.elim fun _ hsc => ?_
  refine (hsc.2.2 1).elim fun _ h => h.2.elim fun LS hscale => ?_
  refine (h_clock_stopped_coupling_power_integral δ M_B c₀ K K' hc₀ hc₀₁).elim fun LI hpow => ?_
  let C : ℝ := 4 + (Finset.Ico 1 q).card * A + B
  have hC1 : 1 ≤ C := (show (1 : ℝ) ≤ 4 by norm_num).trans
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hA.1.le)).trans
      (le_add_of_nonneg_right hB.1.le))
  have hC := zero_lt_one.trans_le hC1
  refine ⟨C, hC, max 1 (max (max LP LR) (max LS LI)), ?_⟩
  intro L hL T hE hS hLoss hFix
  have hL1 := (max_le_iff.mp hL).1
  have hp' := (max_le_iff.mp (max_le_iff.mp hL).2).1
  have hs' := (max_le_iff.mp (max_le_iff.mp hL).2).2
  have sc := hscale L (max_le_iff.mp hs').1 T hE.1 hS
  have poly := hpoly L (max_le_iff.mp hp').1 T hE hS hFix
  have rem := hrem L (max_le_iff.mp hp').2 T hE hS hLoss hFix
  have pt (β : ℝ≥0) (hb : (β : ℝ≥0∞) < criticalIntensity L)
      (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) :
      Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
      -C * flowLambda L β ^ κ ≤ clockDiscrepancyH L β := by
    have hsc' := (sc β hb hs ht).2.2.2.2
    have hl := hsc'.1
    have hn := hsc'.2.1
    have cl := h_clock_H_mass_dominates_pair_bridge_closure L hL1 β (intensity_pos hL1 hs) hb
    have hfin := (cl 0 ⟨le_rfl, hn.le⟩).2.2.1
    have : IsFiniteMeasure (clockH L β) := ⟨hfin⟩
    refine ⟨integrable_const _, ?_⟩
    rw [discrepancy_eq]
    by_cases hl1 : flowLambda L β ≤ 1
    · let z := flowLambda L β ^ (-(2 * κ))
      obtain ⟨hz,haz⟩ := choose_test hl hl1 hk (min_le_left _ _)
      obtain ⟨hzn,_,hr,_,hm,hbound⟩ := rem β hb hs ht z hz
      obtain ⟨_,_,hcut,hcoeff⟩ := poly β hb hs ht
      obtain ⟨μ,he⟩ := closure_measure hb
      have hcl := (cl z ⟨zero_le_one.trans hz.1,hzn⟩).2.2.2
      refine bridge_comparison hq hA.1 hB.1 hl hn hz.1 hzn haz
        (error_power hl hl1 (le_min_iff.mp hk').1) (error_power hl hl1 (le_min_iff.mp hk').2)
        he hfin hcl ?_ (fun k => hcut k z) ?_ hr hm hbound
      · intro k
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hn.le q))
          (Finset.sum_nonneg fun _ _ => (test_bounds hn hz.1 hzn _).1)
      · intro i hi
        obtain ⟨hmi,_,_,hi',hi''⟩ := hcoeff i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
        exact ⟨hmi,hi',hi''⟩
    · have hlarge := one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_rpow (le_of_not_ge hl1) hk.le)
      linarith only [hlarge, ENNReal.toReal_nonneg (a := clockH L β Set.univ)]
  intro β hb hs ht
  refine ⟨(pt β hb hs ht).1, (pt β hb hs ht).2, ?_⟩
  intro β₀ hle htime
  -- Compare with the power integral starting at the entry intensity.
  have powInt := hpow L (max_le_iff.mp hs').2 T hE.1 hS κ hk β₀ β hle hb htime.ge ht
  rw [← htime]
  refine integrate_bound hL1 hle hb hC ?_ powInt.1 powInt.2
  intro v hv hvs hvt
  have hv0 := htime.ge.trans hvs
  have hv' := sc v hv hv0 (hvt.trans ht)
  exact ⟨hv'.1,hv'.2.2.2.1,hv'.2.2.2.2.1,(pt v hv hv0 (hvt.trans ht)).2⟩

end Z6
