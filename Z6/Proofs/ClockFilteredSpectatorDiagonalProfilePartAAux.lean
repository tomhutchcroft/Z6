module

public import Mathlib
public import Z6.Defs.Sec9
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.ClockExteriorVolumeTailByBiasedMoment
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux

/-! # Integrability lemmas for the filtered spectator closure and diagonal -/

public section

open MeasureTheory Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology

namespace Z6.Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartA

theorem filter_norm_le_one {n : ℝ} (hn : 1 / 4 ≤ n) (m N : ℕ) :
    ‖clockFilter m (fun z : ℝ => clockTest n z N)‖ ≤ 1 := by
  let p : ℝ := 1 / 4 / n
  have hn0 : 0 < n := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hn
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hn0).mpr hn
  have hf : (fun z : ℝ => clockTest n z N) =
      fun z => (1 - n⁻¹ * z) ^ N := by
    funext z
    simp [clockTest, div_eq_mul_inv, mul_comm]
  have hcd : ContDiff ℝ m (fun x : ℝ => (1 - x) ^ N) := by fun_prop
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  have he : clockFilter m (fun z : ℝ => clockTest n z N) =
      (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := by
    rw [clockFilter, hf, iteratedDeriv_comp_const_mul hcd,
      iteratedDeriv_comp_const_sub m (· ^ N) 1]
    simp only [iteratedDeriv_pow, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    have hpow : (-1 / 4 : ℝ) ^ m * n⁻¹ ^ m * (-1 : ℝ) ^ m = p ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      dsimp [p]
      ring_nf
    have hsub : n⁻¹ * (1 / 4 : ℝ) = p := by simp [p, div_eq_mul_inv, mul_comm]
    rw [hsub, ← hpow]
    field_simp
  rw [he, Real.norm_of_nonneg (by positivity : 0 ≤
    (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m))]
  simpa [ProbabilityTheory.binomial_real_singleton, hp0, hp1] using
    (measureReal_le_one (μ := ProbabilityTheory.binomial N ⟨p, hp0, hp1⟩) (s := {m}))

theorem cap_closure_finite {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (cap : Finset Site → Site → Site → ℝ≥0)
    (hc : ∀ A u v, cap A u v ≤ 1) :
    IsFiniteMeasure (F18.seedClockSum L β fun U _ b c N =>
      let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
            finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
              (clusterOff U ω x) ∂percolationMeasure L β)
      (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N) := by
  let D := volumeMoment L β 2
  let t := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)
  let w (U : Finset Site) (b c : Site) :=
    (∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
          finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
            (clusterOff U ω x) ∂percolationMeasure L β)) * t
  have hcap (K : Set Site) :
      finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞)) K ≤
        (K.encard : ℝ≥0∞) ^ 2 := by
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      calc
        _ ≤ ∑ _u ∈ A, ∑ _v ∈ A, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by exact_mod_cast hc A u v
        _ = _ := by simp [pow_two, nsmul_eq_mul]
    · simp [finLift, hK]
  have hmoment (U : Finset Site) (x y : {x : Site // x ∉ U}) :
      (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
        finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
          (clusterOff U ω x) ∂percolationMeasure L β) ≤ D :=
    (lintegral_mono' Measure.restrict_le_self fun ω => hcap (clusterOff U ω x)).trans
      (Auxiliary49.offMoment_le_volumeMoment L β U 2 x x.property)
  have hw (U : Finset Site) (b c : Site) : w U b c ≤ D * t := by
    let J (a x : Site) := ENNReal.ofReal (interaction L (x - a))
    have hJ (a : Site) : (∑' x : {x : Site // x ∉ U}, J a x) ≤ 1 :=
      (tsum_comp_le_tsum_of_injective Subtype.val_injective (J a)).trans_eq (Auxiliary702.hrow hL a)
    apply mul_le_mul_left
    calc
      _ ≤ ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U}, J b x * (J c y * D) := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _), mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (hmoment U x y) _) _
      _ ≤ D := by
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        simpa [mul_comm D] using mul_le_mul' (hJ b) (mul_le_mul_left (hJ c) D)
  have hs (ω : Bond → Bool) (A : Finset Site) :
      Auxiliary671.seedValue w (fun _ => 1) ω A ≤ D * t * (A.card : ℝ≥0∞) := by
    unfold Auxiliary671.seedValue
    simp only [mul_one]
    have h := Finset.sum_le_sum fun b (_ : b ∈ A) =>
      Finset.sum_le_sum fun c (_ : c ∈ A) => hw A b c
    refine (ENNReal.div_le_div_right h _).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    convert ENNReal.mul_div_le (a := (A.card : ℝ≥0∞)) (b := D * t * ↑A.card) using 1
    simp only [div_eq_mul_inv]
    ac_rfl
  refine ⟨?_⟩
  change (F18.seedClockSum L β (fun U _ b c N => w U b c • Measure.dirac N)) Set.univ < ⊤
  rw [← lintegral_one, Auxiliary671.seed_lintegral hβ (fun _ N => N) w _ (fun _ => ENNReal.one_ne_top)]
  calc
    _ ≤ ∫⁻ ω, (D * t) * ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      apply lintegral_mono_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
      rw [← hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      exact hs ω A
    _ = D * t * susceptibility L β := by
      rw [lintegral_const_mul _ measurable_encard_cluster, susceptibility]
    _ < ⊤ := ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (volumeMoment_lt_top hβ 2) ENNReal.ofReal_lt_top)
      (susceptibility_lt_top hβ)

theorem sum_cap_pairs (A : Finset Site) (cap : Finset Site → Site → Site → ℝ≥0) :
    (∑ v : Fin 2 → A, (cap A (v 0) (v 1) : ℝ)) = ∑ x ∈ A, ∑ y ∈ A, (cap A x y : ℝ) := by
  calc
    _ = ∑ v : A × A, (cap A v.1 v.2 : ℝ) :=
      Fintype.sum_equiv (finTwoArrowEquiv A) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ x : A, ∑ y ∈ A, (cap A x y : ℝ) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort A (fun y => (cap A x y : ℝ))
        _ = _ := Finset.sum_coe_sort A (fun x => ∑ y ∈ A, (cap A x y : ℝ))

theorem model_from_cycle (m k : ℕ) (R : ℝ) (p : EuclideanSpace ℝ (Fin 6) → ℝ)
    (h : Integrable (fun z => profilePsi z ^ k * p z)
      (omegaMeasure.restrict {z | ‖z‖ ≤ R})) :
    Integrable (fun z => profilePsi z ^ 2 * p z * clockFilterKernel m (profilePsi z))
      (omegaMeasure.restrict {z | ‖z‖ ≤ R}) := by
  let f (z : EuclideanSpace ℝ (Fin 6)) :=
    profilePsi z ^ 2 * clockFilterKernel m (profilePsi z) / profilePsi z ^ k
  have hpos (z : EuclideanSpace ℝ (Fin 6)) : 0 < profilePsi z := by
    unfold profilePsi
    positivity
  have hc : Continuous profilePsi := by
    unfold profilePsi
    exact continuous_const.div (by fun_prop) fun z => by positivity
  have hf : Continuous f := by
    unfold f clockFilterKernel
    exact ((hc.pow 2).mul (((hc.div_const _).pow m).div (by fun_prop) fun z =>
      pow_ne_zero _ (by linarith [hpos z]))).div (hc.pow k) fun z => (pow_pos (hpos z) k).ne'
  have hball : {z : EuclideanSpace ℝ (Fin 6) | ‖z‖ ≤ R} = Metric.closedBall 0 R := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 6)) R) hf.continuousOn
  have hbound : ∀ᵐ z ∂(omegaMeasure.restrict {z | ‖z‖ ≤ R}), ‖f z‖ ≤ C := by
    rw [hball]
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    exact hC z hz
  refine (h.bdd_mul hf.aestronglyMeasurable hbound).congr (ae_of_all _ fun z => ?_)
  dsimp [f]
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_pos (hpos z) k).ne']
  ring

end Z6.Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartA
