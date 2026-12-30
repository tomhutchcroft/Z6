module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
public import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
public import Z6.Foundations.Rerooting
import all Z6.Proofs.ClockGeneratorNormalizedErrorBoundAux
import all Z6.Proofs.ClockGeneratorNormalizedErrorBound
import all Z6.Proofs.LabelledRhsContinuityAux
import all Z6.Proofs.LabelledRhsContinuity
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3

/-!
# Fixed-seed exterior derivative of the clock, conditional on the appended gap

We identify the mixed measure with a cluster average of the deficit observable, differentiate
under the cluster average, split the derivative with the scalar clock decomposition, and bound the
root error by the cost integrand. The appended-gap switching identity is a premise.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6
namespace ClockGeneratorFixedSeedExteriorDerivative

section FseBHelpers

open Auxiliary545 Auxiliary629 Auxiliary671 TreeWitnesses Classical
noncomputable section

variable {L : ℕ} {β : ℝ≥0}

private theorem fseB_fin {α : Type} [MeasurableSpace α]
    (K : Finset Site → Finset Bond → Site → Site → ℕ → Measure α)
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hK : ∀ F E a c N, K F E a c N Set.univ ≤ C) :
    IsFiniteMeasure (F18.seedClockSum L β K) := by
  constructor
  rw [Auxiliary884.kernel_mix, Measure.bind_apply MeasurableSet.univ (Auxiliary884.seedKernel K).measurable.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ω =>
    ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * C) ?_) ?_
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    obtain ⟨F,hF⟩ := (hω 0).exists_finset_coe
    have h1 : 1 ≤ (F.card : ℝ≥0∞) := by
      exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from
        ⟨0,Finset.mem_coe.mp (hF.symm ▸ mem_cluster_self ω 0)⟩)
    rw [Auxiliary884.kernel_eq K ω F hF.symm,smul_apply,smul_eq_mul,← hF]
    refine (mul_le_of_le_one_left' (by simpa using ENNReal.inv_le_inv.mpr h1)).trans ?_
    simp only [_root_.sum_apply]
    refine (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun c _ => hK F _ a c _))).trans ?_
    simp [pow_two,mul_assoc]
  · rw [lintegral_mul_const' _ _ hC]
    exact ENNReal.mul_lt_top (volumeMoment_lt_top hb 2) hC.lt_top

private theorem fseB_mixed (hβ : (β : ℝ≥0∞) < criticalIntensity L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} {D : ℝ} (hφ : ∀ n, |φ n| ≤ D) :
    IsFiniteMeasure (F18.seedClockSum L β fun F _ x y N =>
      ENNReal.ofReal (clockDeficit L b F 1 1 x y) • Measure.dirac N) ∧
    Integrable φ (F18.seedClockSum L β fun F _ x y N =>
      ENNReal.ofReal (clockDeficit L b F 1 1 x y) • Measure.dirac N) ∧
    ∫ N, φ N ∂(F18.seedClockSum L β fun F _ x y N =>
      ENNReal.ofReal (clockDeficit L b F 1 1 x y) • Measure.dirac N) =
      ∫ ω, Auxiliary633.obs (Auxiliary633.valK L b) φ ω ∂percolationMeasure L β := by
  let K := fun (F : Finset Site) (_ : Finset Bond) (a c : Site) (N : ℕ) =>
    ENNReal.ofReal (clockDeficit L b F 1 1 a c) • (Measure.dirac N : Measure ℕ)
  have hK : ∀ F E a c N, K F E a c N Set.univ ≤ ENNReal.ofReal (Auxiliary629.cap L b) :=
    fun F _ a c _ => by simpa [K] using Auxiliary629.deficit_bound hb F a c
  have hfin := fseB_fin K hβ ENNReal.ofReal_ne_top hK
  refine ⟨hfin, Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable D
    (ae_of_all _ fun n => by simpa using hφ n), ?_⟩
  have he := Auxiliary884.seedIntegral K hβ (C := ENNReal.ofReal (Auxiliary629.cap L b)) ENNReal.ofReal_ne_top hK
    (fun p => (φ p : ℂ)) (measurable_of_countable _) (D := D) (fun p => by simpa using hφ p)
    (fun F a c N => ((Auxiliary633.valK L b F a c * φ N : ℝ) : ℂ)) (fun F E a c N => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (Auxiliary631.clockDeficit_nonneg hb ..)]
      simp [Complex.real_smul, Auxiliary633.valK])
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  refine he.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [Auxiliary633.obs, Auxiliary629.weighted, finLift]; split <;> simp

-- Differentiate under the cluster average.
private theorem fseB_hasDerivAt (hL : 1 ≤ L) (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|)) :
    HasDerivAt (fun x : ℝ => ∫ ω, Auxiliary633.obs (Auxiliary633.valK L x.toNNReal) φ ω ∂percolationMeasure L β)
      (∫ ω, Auxiliary633.obs (Auxiliary633.dClock L β) φ ω ∂percolationMeasure L β) (β : ℝ) := by
  obtain ⟨D, hD'⟩ := hφ
  have hd (n : ℕ) : |φ n| ≤ D := hD' (Set.mem_range_self n)
  obtain ⟨t, hbt, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hbt' : (β : ℝ) < t := by exact_mod_cast hbt
  have h₀ := NNReal.coe_pos.mpr hβ0
  let I := Set.Ioo (0 : ℝ) t
  have hI : I ∈ 𝓝 (β : ℝ) := Ioo_mem_nhds h₀ hbt'
  have hh (x : ℝ) (hx : x ∈ I) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from hx.2).le
  have hpt (x : ℝ) (hx : x ∈ I) : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := subcrit (hh x hx) ht
  let B := (12 * M L t 1 + 1) * M L t 1 * M L t 2
  have hB : 0 ≤ B := by have := mp L t 1; have := mp L t 2; unfold B; positivity
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hd 0)
  have hbi : Integrable (fun ω : Bond → Bool => (((cluster ω 0).encard : ℝ≥0∞) ^ 1).toReal * (B * D))
      (percolationMeasure L β) :=
    (integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const 1).aemeasurable
      (volumeMoment_lt_top hβ 1).ne).mul_const (B * D)
  have hbd : ∀ᵐ ω ∂percolationMeasure L β, ∀ x ∈ I, ‖Auxiliary633.obs (Auxiliary633.dClock L x.toNNReal) φ ω‖ ≤
      (((cluster ω 0).encard : ℝ≥0∞) ^ 1).toReal * (B * D) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hw
    obtain ⟨U, hU⟩ := (hw 0).exists_finset_coe
    intro x hx
    simpa [← hU, sz] using Auxiliary633.obs_bound (le_refl ω) hU.symm hB hD0
      (fun U a c => Auxiliary633.dClock_bound hL ht (hh x hx) U a c) hd
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := percolationMeasure L β)
    (F := fun (x : ℝ) ω => Auxiliary633.obs (Auxiliary633.valK L x.toNNReal) φ ω)
    (F' := fun (x : ℝ) ω => Auxiliary633.obs (Auxiliary633.dClock L x.toNNReal) φ ω) (x₀ := (β : ℝ)) (s := I) hI
    (Eventually.of_forall fun x => (Auxiliary633.obs_meas ..).aestronglyMeasurable)
    (by simpa only [Real.toNNReal_coe] using Auxiliary633.obs_int hβ ⟨D, hD'⟩ (cap_nonneg L β)
          (Auxiliary633.valK_bound hL hβ le_rfl))
    (Auxiliary633.obs_meas ..).aestronglyMeasurable hbd hbi
    (ae_of_all _ fun ω x hx => by
      have hp : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx.1
      have := Auxiliary633.obs_deriv hL hp (hpt x hx) φ ω
      rwa [Real.coe_toNNReal _ hx.1.le] at this)
  simpa only [Real.toNNReal_coe] using hF.2

-- Pointwise splitting of the derivative observable.
private theorem fseB_pointwise (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (ω : Bond → Bool) :
    Auxiliary633.obs (Auxiliary633.dClock L β) φ ω =
      2 * flowG L β * chiReal L β * Auxiliary633.obs (Auxiliary633.valK L β) φ ω + Auxiliary633.obs (Auxiliary633.src L β) φ ω +
      Auxiliary633.obs (fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
        Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a) φ ω +
      Auxiliary633.obs (fun U a c => Auxiliary633.app L β U a c + Auxiliary633.app L β U c a) φ ω := by
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨U, hu⟩ := h.exists_finset_coe
    have flip (f : Site → Site → ℝ) : (∑ b ∈ U, ∑ c ∈ U, f c b * φ (pivotalDist ω b c)) =
        ∑ b ∈ U, ∑ c ∈ U, f b c * φ (pivotalDist ω b c) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by rw [Auxiliary633.sym_dist]
    simp only [Auxiliary633.obs, Auxiliary629.weighted, ← hu, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Auxiliary633.dClock_eq hL hb, add_mul, Finset.sum_add_distrib,
      flip (Auxiliary633.src L β U)]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  · simp [Auxiliary633.obs, Auxiliary629.weighted, finLift, h]

private theorem fseB_dClock_average (hL : 1 ≤ L) (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|))
    (hW : Integrable (Auxiliary633.obs (fun U a c => Auxiliary633.app L β U a c + Auxiliary633.app L β U c a) φ)
      (percolationMeasure L β)) :
    ∫ ω, Auxiliary633.obs (Auxiliary633.dClock L β) φ ω ∂percolationMeasure L β =
      2 * flowG L β * chiReal L β * (∫ N, φ N ∂clockMuH L β) +
      cycleUnitU L β 3 * clockCycleSource L β φ +
      (∫ ω, Auxiliary633.obs (fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
        Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a) φ ω ∂percolationMeasure L β) +
      ∫ ω, Auxiliary633.obs (fun U a c => Auxiliary633.app L β U a c + Auxiliary633.app L β U c a) φ ω
        ∂percolationMeasure L β := by
  obtain ⟨D, hD'⟩ := hφ
  have hd (n : ℕ) : |φ n| ≤ D := hD' (Set.mem_range_self n)
  have hφ : BddAbove (Set.range fun N => |φ N|) := ⟨D, hD'⟩
  have hv := Auxiliary633.obs_int hβ hφ (cap_nonneg L β) (Auxiliary633.valK_bound hL hβ le_rfl)
  have hs := Auxiliary633.obs_int hβ hφ (f := Auxiliary633.src L β) (mul_nonneg (mp L β 1) (mp L β 2)) fun U a c =>
    (Complex.abs_re_le_norm _).trans ((Auxiliary884.sourceReg hL hβ (f := fun _ => 1) (by simp) U a c).2 β le_rfl)
  have hr := Auxiliary633.obs_int hβ hφ (f := fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
        Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a)
    (C := 2 * (2 * M L β 1 + |flowG L β * chiReal L β|) * cap L β)
    (by have := mp L β 1; have := cap_nonneg L β; positivity)
    fun U a c => ((Auxiliary633.cost_bounds hL hβ U a c).1).trans (Auxiliary633.cost_bounds hL hβ U a c).2
  have he : (fun ω => Auxiliary633.obs (Auxiliary633.dClock L β) φ ω) = fun ω =>
      2 * flowG L β * chiReal L β * Auxiliary633.obs (Auxiliary633.valK L β) φ ω + Auxiliary633.obs (Auxiliary633.src L β) φ ω +
      Auxiliary633.obs (fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
        Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a) φ ω +
      Auxiliary633.obs (fun U a c => Auxiliary633.app L β U a c + Auxiliary633.app L β U c a) φ ω :=
    funext fun ω => fseB_pointwise hL hβ φ ω
  have h1 : Integrable (fun ω => 2 * flowG L β * chiReal L β * Auxiliary633.obs (Auxiliary633.valK L β) φ ω)
      (percolationMeasure L β) := hv.const_mul _
  have h2 : Integrable (fun ω => 2 * flowG L β * chiReal L β * Auxiliary633.obs (Auxiliary633.valK L β) φ ω +
      Auxiliary633.obs (Auxiliary633.src L β) φ ω) (percolationMeasure L β) := h1.add hs
  have h3 : Integrable (fun ω => 2 * flowG L β * chiReal L β * Auxiliary633.obs (Auxiliary633.valK L β) φ ω +
      Auxiliary633.obs (Auxiliary633.src L β) φ ω + Auxiliary633.obs (fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
        Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a) φ ω) (percolationMeasure L β) := h2.add hr
  rw [he, integral_add h3 hW, integral_add h2 hr, integral_add h1 hs, integral_const_mul,
    ← Auxiliary633.average hβ hd, ← Auxiliary633.src_avg hL hβ0 hβ hd]

-- As for rem_bound in ClockGeneratorNormalizedErrorBound.
private theorem fseB_root_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ}
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    |∫ ω, Auxiliary633.obs (fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
        Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a) φ ω ∂percolationMeasure L β| ≤
      (⨆ N, |φ N|) * clusterAverageReal L β (finLift fun F =>
        let f := fun A y => clockSigmaOne L β F A * momentDeletionIncrement L β F A 1 y
        ∑ b ∈ F, ∑ c ∈ F, F18.rootErrors L β F b c f f) := by
  let z := weighted (fun _ => finLift fun F => ∑ b ∈ F, ∑ c ∈ F, Auxiliary633.cost L β F b c)
  let C := 2 * (2 * M L β 1 + |flowG L β * chiReal L β|) * cap L β
  have h (U : Finset Site) (a c : Site) : |Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
      Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a| ≤ Auxiliary633.cost L β U a c := (Auxiliary633.cost_bounds hL hb U a c).1
  have hi : Integrable z (percolationMeasure L β) := by
    have hk := integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const 1).aemeasurable
      (volumeMoment_lt_top hb 1).ne
    refine (hk.mul_const C).mono' (weighted_meas (fun F _ => ∑ b ∈ F, ∑ c ∈ F, Auxiliary633.cost L β F b c)
      (fun _ => measurable_const)).aestronglyMeasurable ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    obtain ⟨U, hU⟩ := (hw 0).exists_finset_coe
    have hu : 0 < (U.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show U.Nonempty from ⟨0, by rw [← Finset.mem_coe, hU]; exact mem_cluster_self ..⟩)
    change ‖z ω‖ ≤ _
    simp only [z, weighted, ← hU, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, Real.norm_eq_abs, pow_one]
    have hn : 0 ≤ ∑ b ∈ U, ∑ c ∈ U, Auxiliary633.cost L β U b c := Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun c _ => (abs_nonneg _).trans (h U a c)
    rw [abs_of_nonneg (div_nonneg hn hu.le), div_le_iff₀ hu]
    calc
      _ ≤ ∑ _a ∈ U, ∑ _c ∈ U, C := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun c _ => (Auxiliary633.cost_bounds hL hb U a c).2
      _ = _ := by simp; ring
  have hm := hi.const_mul (⨆ n, |φ n|)
  have hh : ∀ᵐ ω ∂percolationMeasure L β, ‖Auxiliary633.obs (fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
      Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a) φ ω‖ ≤ (⨆ n, |φ n|) * z ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    obtain ⟨U, hU⟩ := (hw 0).exists_finset_coe
    dsimp only [z]
    rw [Auxiliary633.obs, weighted, weighted, ← hU, finLift_coe, finLift_coe, Real.norm_eq_abs, abs_div,
      abs_of_nonneg ENNReal.toReal_nonneg, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul (le_ciSup hφ _) (h U a c) (abs_nonneg _) ((abs_nonneg _).trans (le_ciSup hφ 0))
  have hc := norm_integral_le_of_norm_le hm hh
  rw [integral_const_mul, Real.norm_eq_abs] at hc
  exact hc

private theorem fseB_gaps_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ}
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (fun N : ℕ => ∑ j ∈ Finset.range N, φ j) (clockMuH L β) := by
  obtain ⟨D, hD⟩ := hφ
  have hb (n : ℕ) : |φ n| ≤ D := hD (Set.mem_range_self n)
  have hp := (abs_nonneg _).trans (hb 0)
  have hi : Integrable (fun n : ℕ => (n : ℝ) * (3 * D)) (clockMuH L β) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_mul, Real.eNorm_natCast,
      Real.eNorm_of_nonneg (show 0 ≤ 3 * D by positivity)]
    exact lt_top_iff_ne_top.mpr (Auxiliary629.clock_finite hβ (fun _ => ENNReal.ofReal (3 * D)) (M := 3 * D)
      (fun _ => le_rfl))
  refine hi.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n => ?_)
  have hs : ‖∑ j ∈ Finset.range n, φ j‖ ≤ (n : ℝ) * D := by
    refine (norm_sum_le ..).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => hb i)
  refine hs.trans ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem fseB_phi_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} {D : ℝ}
    (hd : ∀ n, |φ n| ≤ D) : Integrable φ (clockMuH L β) := by
  have hfin : IsFiniteMeasure (clockSeedH L β) := by
    let K := fun (F : Finset Site) (_ : Finset Bond) (a c : Site) (N : ℕ) =>
      ENNReal.ofReal (clockDeficit L β F 1 1 a c) • (Measure.dirac (F, N) : Measure (Finset Site × ℕ))
    exact fseB_fin K hβ (C := ENNReal.ofReal (Auxiliary629.cap L β)) ENNReal.ofReal_ne_top
      (fun F _ a c _ => by simpa [K] using Auxiliary629.deficit_bound hβ F a c)
  have : IsFiniteMeasure (clockMuH L β) := by unfold clockMuH; infer_instance
  exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable D
    (ae_of_all _ fun n => by simpa using hd n)

end

end FseBHelpers

theorem fixed_seed_derivative_of_gap {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|))
    (h_gap :
      let app (U : Finset Site) (a c : Site) : ℝ :=
        (Auxiliary545.T L β U {a} fun X => ((∑ y ∈ X, clockDeficit L β (U ∪ X) 1 1 y c : ℝ) : ℂ)).re
      let W (ω : Bond → Bool) : ℝ := Auxiliary629.weighted (fun ω' => finLift fun U : Finset Site =>
        ∑ a ∈ U, ∑ c ∈ U, (app U a c + app U c a) * φ (pivotalDist ω' a c)) ω
      Integrable W (percolationMeasure L β) ∧
      ∫ ω, W ω ∂percolationMeasure L β =
        2 * switchingFactor L β * ∫ N, (∑ j ∈ Finset.range N, φ j) ∂clockMuH L β) :
    let mixed (b : ℝ≥0) := F18.seedClockSum L β fun F _ x y N =>
      ENNReal.ofReal (clockDeficit L b F 1 1 x y) • Measure.dirac N
    let rootBound := clusterAverageReal L β (finLift fun F =>
      let f := fun A y => clockSigmaOne L β F A * momentDeletionIncrement L β F A 1 y
      ∑ b ∈ F, ∑ c ∈ F, F18.rootErrors L β F b c f f)
    let gaps (N : ℕ) := ∑ j ∈ Finset.range N, φ j
    Integrable φ (clockMuH L β) ∧ Integrable gaps (clockMuH L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → Integrable φ (mixed b)) ∧
    ∃ R : ℝ,
      HasDerivWithinAt (fun b : ℝ => ∫ N, φ N ∂mixed b.toNNReal)
        (cycleUnitU L β 3 * clockCycleSource L β φ +
          2 * flowG L β * chiReal L β * (∫ N, φ N ∂clockMuH L β) +
          2 * switchingFactor L β * (∫ N, gaps N ∂clockMuH L β) + R)
        (Set.Ici 0) (β : ℝ) ∧
      |R| ≤ (⨆ N, |φ N|) * rootBound := by
  intro mixed rootBound gaps
  obtain ⟨D, hD'⟩ := id hφ
  have hd (n : ℕ) : |φ n| ≤ D := hD' (Set.mem_range_self n)
  obtain ⟨hWi, hWe⟩ := h_gap
  have hWi' : Integrable (Auxiliary633.obs (fun U a c => Auxiliary633.app L β U a c + Auxiliary633.app L β U c a) φ)
      (percolationMeasure L β) := hWi
  have hWe' : ∫ ω, Auxiliary633.obs (fun U a c => Auxiliary633.app L β U a c + Auxiliary633.app L β U c a) φ ω
      ∂percolationMeasure L β = 2 * switchingFactor L β * ∫ N, gaps N ∂clockMuH L β := hWe
  refine ⟨fseB_phi_integrable hβ hd, fseB_gaps_integrable hβ hφ, Auxiliary633.source_integrable hL hβ0 hβ hφ,
    fun b hb => (fseB_mixed hβ hb hd).2.1, ?_⟩
  refine ⟨∫ ω, Auxiliary633.obs (fun U a c => Auxiliary633.charge L β U (Auxiliary633.sig L β U) a c +
        Auxiliary633.charge L β U (Auxiliary633.sig L β U) c a) φ ω ∂percolationMeasure L β, ?_,
    fseB_root_bound hL hβ hφ⟩
  have hder := fseB_hasDerivAt hL hβ0 hβ hφ
  have hv : ∀ᶠ x : ℝ in 𝓝 (β : ℝ), ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.continuous_ofReal.tendsto _).eventually (gt_mem_nhds (by simpa using hβ))
  have hev : (fun b : ℝ => ∫ N, φ N ∂mixed b.toNNReal) =ᶠ[𝓝 (β : ℝ)]
      fun x : ℝ => ∫ ω, Auxiliary633.obs (Auxiliary633.valK L x.toNNReal) φ ω ∂percolationMeasure L β := by
    filter_upwards [hv] with x hx
    exact (fseB_mixed hβ (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hx) hd).2.2
  have hval := fseB_dClock_average hL hβ0 hβ hφ hWi'
  rw [hWe'] at hval
  have h := (hder.congr_of_eventuallyEq hev).hasDerivWithinAt (s := Set.Ici 0)
  rw [hval] at h
  convert h using 1
  ring

end ClockGeneratorFixedSeedExteriorDerivative
end Z6
