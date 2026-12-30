module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Common.FlowRatesContinuous
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TreeGraph
import Z6.Proofs.ClockGeneratorLatticeIntegralIdentitiesAux

/-! # Lattice clock generator integrals -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1049
noncomputable section
open Classical Auxiliary671
open Auxiliary545 hiding Site
open Auxiliary629 (weighted)

variable {L : ℕ} {b t : ℝ≥0}

private def markedLaw (L : ℕ) (b : ℝ≥0) (w : Block → Site → Site → ℝ) : Measure ℕ :=
  F18.seedClockSum L b fun F _ a c N => ENNReal.ofReal (w F a c) • Measure.dirac N

private theorem positiveObs {w : Block → Site → Site → ℝ} {ψ : ℕ → ℝ}
    (hw : ∀ F a c, 0 ≤ w F a c) (hψ : ∀ n, 0 ≤ ψ n) (ω : Bond → Bool) :
    finLift (fun F => seedValue (fun F a c => ENNReal.ofReal (w F a c))
      (fun n => ENNReal.ofReal (ψ n)) ω F) (cluster ω 0) =
      ENNReal.ofReal (seedObservable w ψ ω) := by
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨F, hF⟩ := h.exists_finset_coe
    have hp : (0 : ℝ) < F.card := by
      exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from
        ⟨0, by rw [← Finset.mem_coe, hF]; exact mem_cluster_self ..⟩)
    simp only [seedObservable, weighted, ← hF, finLift_coe, seedValue, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun c _ => mul_nonneg (hw ..) (hψ _))]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by
      rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hw ..) (hψ _))]
      exact Finset.sum_congr rfl fun c _ => (ENNReal.ofReal_mul (hw ..)).symm
  · simp [seedObservable, weighted, finLift, h]

private theorem obsNonneg {w : Block → Site → Site → ℝ} {ψ : ℕ → ℝ}
    (hw : ∀ F a c, 0 ≤ w F a c) (hψ : ∀ n, 0 ≤ ψ n) (ω : Bond → Bool) :
    0 ≤ seedObservable w ψ ω := by
  have hF (F : Block) : 0 ≤ ∑ a ∈ F, ∑ c ∈ F, w F a c * ψ (pivotalDist ω a c) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => mul_nonneg (hw ..) (hψ _)
  unfold seedObservable weighted
  refine div_nonneg ?_ ENNReal.toReal_nonneg
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨F,hF'⟩ := h.exists_finset_coe
    simpa only [← hF', finLift_coe] using hF F
  · simp [finLift, h]

private theorem markLIntegral (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (w : Block → Site → Site → ℝ) (ψ : ℕ → ℝ≥0∞) (hψ : ∀ n, ψ n ≠ ⊤) :
    (∫⁻ n, ψ n ∂markedLaw L b w) =
      ∫⁻ ω, finLift (fun F => seedValue (fun F a c => ENNReal.ofReal (w F a c)) ψ ω F)
        (cluster ω 0) ∂percolationMeasure L b :=
  seed_lintegral hb (fun _ n => n) _ ψ hψ

private theorem testPositive {α : Type} [MeasurableSpace α] {μ : Measure α}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {w : Block → Site → Site → ℝ}
    {f : α → ℝ} {ψ : ℕ → ℝ} {C D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hw : ∀ F a c, 0 ≤ w F a c)
    (hwb : ∀ F a c, |w F a c| ≤ C * sz F ^ d)
    (hψ : ∀ n, 0 ≤ ψ n) (hψb : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j)
    (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p)
    (he : (∫⁻ p, ENNReal.ofReal (f p) ∂μ) = ∫⁻ n, ENNReal.ofReal (ψ n) ∂markedLaw L b w) :
    Integrable f μ ∧ (∫ p, f p ∂μ) = ∫ ω, seedObservable w ψ ω ∂percolationMeasure L b := by
  have hm := integrable_toReal_of_lintegral_ne_top
    (μ := percolationMeasure L b) (measurable_encard_cluster.pow_const (d+j+1)).aemeasurable
    (volumeMoment_lt_top hb (d+j+1)).ne
  have hi : Integrable (seedObservable w ψ) (percolationMeasure L b) := by
    refine (hm.mul_const (C*D)).mono' (obs_meas w ψ).aestronglyMeasurable ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    obtain ⟨F,hF⟩ := (hω 0).exists_finset_coe
    simpa [← hF, sz, ENNReal.toReal_pow] using obs_bound (le_refl ω) hF.symm hC hD hwb hψb
  rw [markLIntegral hb w _ (fun _ => ENNReal.ofReal_ne_top),
    lintegral_congr (positiveObs hw hψ)] at he
  have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ (obsNonneg hw hψ))).mp hi.hasFiniteIntegral
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf₀)).mpr (he.trans_lt hfin)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (obsNonneg hw hψ)) (obs_meas w ψ).aestronglyMeasurable, he]

private theorem testMarked {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {μ : Measure α}
    {w : Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hw : ∀ F a c, 0 ≤ w F a c)
    (hwb : ∀ F a c, |w F a c| ≤ C * sz F ^ d)
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j)
    (r : α → ℝ) (N : α → ℕ) (hr : ∀ p, 0 ≤ r p)
    (he : ∀ g : ℕ → ℝ≥0∞, (∀ n, g n ≠ ⊤) →
      (∫⁻ p, ENNReal.ofReal (r p) * g (N p) ∂μ) = ∫⁻ n, g n ∂markedLaw L b w) :
    Integrable (fun p => r p * ψ (N p)) μ ∧
      (∫ p, r p * ψ (N p) ∂μ) = ∫ ω, seedObservable w ψ ω ∂percolationMeasure L b := by
  let ψpos (n : ℕ) := max (ψ n) 0
  let ψneg (n : ℕ) := max (-ψ n) 0
  have hsplit (n) : ψpos n - ψneg n = ψ n := by
    by_cases hn : 0 ≤ ψ n
    · simp [ψpos, ψneg, hn]
    · simp [ψpos, ψneg, le_of_lt (lt_of_not_ge hn)]
  have hpos (n : ℕ) : 0 ≤ ψpos n := le_max_right _ _
  have hneg (n : ℕ) : 0 ≤ ψneg n := le_max_right _ _
  have hposb (n : ℕ) : |ψpos n| ≤ D * (n : ℝ) ^ j := by
    rw [abs_of_nonneg (hpos n)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hψ n)
  have hnegb (n : ℕ) : |ψneg n| ≤ D * (n : ℝ) ^ j := by
    rw [abs_of_nonneg (hneg n)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hψ n)
  have he' (u : ℕ → ℝ) :
      (∫⁻ p, ENNReal.ofReal (r p * u (N p)) ∂μ) =
        ∫⁻ n, ENNReal.ofReal (u n) ∂markedLaw L b w := by
    simp_rw [ENNReal.ofReal_mul (hr _)]
    exact he _ (fun _ => ENNReal.ofReal_ne_top)
  have hp := testPositive hb hC hD hw hwb hpos hposb (measurable_of_countable _)
    (fun p => mul_nonneg (hr p) (hpos (N p))) (he' ψpos)
  have hn := testPositive hb hC hD hw hwb hneg hnegb (measurable_of_countable _)
    (fun p => mul_nonneg (hr p) (hneg (N p))) (he' ψneg)
  have hlin : (fun p => r p * ψ (N p)) = fun p => r p * ψpos (N p) - r p * ψneg (N p) := by
    funext p
    rw [← mul_sub, hsplit]
  have hInt (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ D * (n : ℝ)^j) :
      Integrable (seedObservable w u) (percolationMeasure L b) := by
    have hm := integrable_toReal_of_lintegral_ne_top
      (μ := percolationMeasure L b) (measurable_encard_cluster.pow_const (d+j+1)).aemeasurable
      (volumeMoment_lt_top hb (d+j+1)).ne
    refine (hm.mul_const (C*D)).mono' (obs_meas w u).aestronglyMeasurable ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    obtain ⟨F,hF⟩ := (hω 0).exists_finset_coe
    simpa [← hF, sz, ENNReal.toReal_pow] using obs_bound (le_refl ω) hF.symm hC hD hwb hu
  rw [hlin]
  refine ⟨hp.1.sub hn.1, ?_⟩
  rw [integral_sub hp.1 hn.1, hp.2, hn.2, ← integral_sub (hInt _ hposb) (hInt _ hnegb)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨F,hF⟩ := h.exists_finset_coe
    simp only [seedObservable, weighted, ← hF, finLift_coe, ← sub_div, ← Finset.sum_sub_distrib,
      ← mul_sub, hsplit]
  · simp [seedObservable, weighted, finLift, h]

private def clockWeight (L : ℕ) (b : ℝ≥0) (k : ℕ+) (d : ℕ)
    (F : Block) (a c : Site) : ℝ := sz F ^ d * clockDeficit L b F 1 k a c

private theorem clockWeight_lintegral (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ψ : ℕ → ℝ≥0∞) (hψ : ∀ n, ψ n ≠ ⊤) :
    (∫⁻ n, ψ n ∂clockMuH L b) = ∫⁻ n, ψ n ∂markedLaw L b (clockWeight L b 1 0) ∧
    (∫⁻ n, ψ n ∂clockMuZH L b) = ∫⁻ n, ψ n ∂markedLaw L b (clockWeight L b 1 1) ∧
    (∫⁻ n, ψ n ∂clockMuK L b) = ∫⁻ n, ψ n ∂markedLaw L b (clockWeight L b 2 0) := by
  have he (k : ℕ+) (d : ℕ) (F : Block) (a c : Site) :
      ENNReal.ofReal (clockWeight L b k d F a c) = Auxiliary671.seedWeight L b k d F a c := by
    simp only [clockWeight, Auxiliary671.seedWeight, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      sz, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨?_, ?_, ?_⟩ <;> rw [markLIntegral hb _ ψ hψ] <;> simp_rw [he]
  · exact Auxiliary671.lintegral_muH hb ψ hψ
  · exact Auxiliary671.lintegral_muZH hb ψ hψ
  · exact Auxiliary671.lintegral_muK hb ψ hψ

private theorem clockWeight_bound (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hb : b ≤ t) (k : ℕ+) (d : ℕ) (F : Block) (a c : Site) :
    |clockWeight L b k d F a c| ≤ (M L t 1 * M L t k) * sz F ^ d := by
  rw [clockWeight, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (deficit_nonneg (subcrit hb ht) F a c k)), mul_comm]
  exact mul_le_mul_of_nonneg_right (deficit_bound hL hb ht F 1 k a c) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem clockWeight_nonneg (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ+) (d : ℕ) (F : Block) (a c : Site) : 0 ≤ clockWeight L b k d F a c :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (deficit_nonneg hb F a c k)

private theorem clockTests (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    {ψ : ℕ → ℝ} {D : ℝ} {j : ℕ} (hD : 0 ≤ D) (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ)^j) :
    (Integrable ψ (clockMuH L b) ∧ (∫ n, ψ n ∂clockMuH L b) =
      ∫ ω, seedObservable (clockWeight L b 1 0) ψ ω ∂percolationMeasure L b) ∧
    (Integrable ψ (clockMuZH L b) ∧ (∫ n, ψ n ∂clockMuZH L b) =
      ∫ ω, seedObservable (clockWeight L b 1 1) ψ ω ∂percolationMeasure L b) ∧
    (Integrable ψ (clockMuK L b) ∧ (∫ n, ψ n ∂clockMuK L b) =
      ∫ ω, seedObservable (clockWeight L b 2 0) ψ ω ∂percolationMeasure L b) := by
  have hb := subcrit hbt ht
  have h (μ : Measure ℕ) (k : ℕ+) (d : ℕ)
      (he : ∀ g : ℕ → ℝ≥0∞, (∀ n, g n ≠ ⊤) →
        (∫⁻ n, g n ∂μ) = ∫⁻ n, g n ∂markedLaw L b (clockWeight L b k d)) :=
    testMarked hb (μ := μ) (mul_nonneg (mp L t 1) (mp L t k)) hD (clockWeight_nonneg hb k d)
      (clockWeight_bound hL ht hbt k d) hψ (fun _ => 1) id (fun _ => zero_le_one)
      (fun g hg => by simpa using he g hg)
  exact ⟨by simpa using h _ 1 0 (fun g hg => (clockWeight_lintegral hb g hg).1),
    by simpa using h _ 1 1 (fun g hg => (clockWeight_lintegral hb g hg).2.1),
    by simpa using h _ 2 0 (fun g hg => (clockWeight_lintegral hb g hg).2.2)⟩

private theorem clockWeight_continuous (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ+) (d : ℕ) (F : Block) (a c : Site) :
    ContinuousOn (fun b => clockWeight L b k d F a c) (Iic t) :=
  (deficit_continuous ht F 1 k a c).const_mul _

private theorem clockExpectationsC1 (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {ψ : ℕ → ℝ} {D : ℝ} {j : ℕ} (hD : 0 ≤ D) (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ)^j) :
    let H := fun x : ℝ => ∫ n, ψ n ∂clockMuH L x.toNNReal
    let V := fun x : ℝ => ∫ n, ψ n ∂(clockMuZH L x.toNNReal + clockMuK L x.toNNReal)
    (∀ x ∈ Ioo (0 : ℝ) (t : ℝ), DifferentiableAt ℝ H x ∧ DifferentiableAt ℝ V x) ∧
    ContinuousOn (deriv H) (Ioo 0 (t : ℝ)) ∧ ContinuousOn (deriv V) (Ioo 0 (t : ℝ)) := by
  intro H V
  let I := Ioo (0 : ℝ) (t : ℝ)
  have hi (x : ℝ) (hx : x ∈ I) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from hx.2).le
  let Q (k : ℕ+) (d : ℕ) (x : ℝ) :=
    ∫ ω, seedObservable (clockWeight L x.toNNReal k d) ψ ω ∂percolationMeasure L x.toNNReal
  have hQ (k : ℕ+) (d : ℕ) :
      (∀ x ∈ I, DifferentiableAt ℝ (Q k d) x) ∧ ContinuousOn (deriv (Q k d)) I := by
    obtain ⟨C,W,hC,hc,hW,hd⟩ := deficitRegular hL ht k
    refine seedDifferentiable (w := fun b => clockWeight L b k d)
      (dw := fun b F a c => sz F ^ d * W b F a c) (ψ := ψ) (d := d) (j := j)
      hL ht (mul_nonneg (mp L t 1) (mp L t k)) hC hD
      (fun b hb => clockWeight_bound hL ht hb k d)
      ?_ (clockWeight_continuous ht k d) (fun F a c => (hc F a c).const_mul _) ?_ hψ
    · intro b hb F a c
      have hn : 0 ≤ sz F ^ d := pow_nonneg (Nat.cast_nonneg _) _
      rw [abs_mul, abs_of_nonneg hn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hW b hb F a c) hn
    · exact fun b hb hp F a c => (hd b hb hp F a c).const_mul _
  have heH (x : ℝ) (hx : x ∈ I) : H x = Q 1 0 x :=
    (clockTests hL ht (hi x hx) hD hψ).1.2
  have heV : EqOn V (Q 1 1 + Q 2 0) I := by
    intro x hx
    obtain ⟨_, ⟨hiZ,hZ⟩, ⟨hiK,hK⟩⟩ := clockTests hL ht (hi x hx) hD hψ
    exact (integral_add_measure hiZ hiK).trans (congrArg₂ (· + ·) hZ hK)
  have ev {f g : ℝ → ℝ} (h : EqOn f g I) (x : ℝ) (hx : x ∈ I) : f =ᶠ[𝓝 x] g :=
    Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy => h hy
  have hV (x : ℝ) (hx : x ∈ I) := ((hQ 1 1).1 x hx).add ((hQ 2 0).1 x hx)
  exact ⟨fun x hx => ⟨((hQ 1 0).1 x hx).congr_of_eventuallyEq (ev heH x hx),
      (hV x hx).congr_of_eventuallyEq (ev heV x hx)⟩,
    (hQ 1 0).2.congr fun x hx => (ev heH x hx).deriv_eq,
    ((hQ 1 1).2.add (hQ 2 0).2).congr fun x hx => by
      simp only [Pi.add_apply]
      rw [← deriv_add ((hQ 1 1).1 x hx) ((hQ 2 0).1 x hx), (ev heV x hx).deriv_eq]⟩

private theorem clockTests_continuous (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {ψ : ℕ → ℝ} {D : ℝ} {j : ℕ} (hD : 0 ≤ D) (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ)^j) :
    ContinuousOn (fun b : ℝ≥0 => ∫ n, ψ n ∂clockMuH L b) (Iic t) ∧
    ContinuousOn (fun b : ℝ≥0 => ∫ n, ψ n ∂(clockMuZH L b + clockMuK L b)) (Iic t) := by
  have hc (k : ℕ+) (d : ℕ) := seedContinuous ht (mul_nonneg (mp L t 1) (mp L t k)) hD
    (fun _ hb => clockWeight_bound hL ht hb k d) (clockWeight_continuous ht k d) hψ
  refine ⟨(hc 1 0).congr fun b hb => (clockTests hL ht hb hD hψ).1.2, ((hc 1 1).add (hc 2 0)).congr ?_⟩
  intro b hb
  obtain ⟨_, ⟨hiZ,hZ⟩, ⟨hiK,hK⟩⟩ := clockTests hL ht hb hD hψ
  exact (integral_add_measure hiZ hiK).trans (congrArg₂ (· + ·) hZ hK)

private abbrev Ω := Bond → Bool

private theorem restClusters {U A : Block} {ω : Ω} (h : (A : Set Site) ∈ clustersOff U ω) :
    {B : Set Site | B ∈ clustersOff U ω ∧ B ≠ ↑A} = clustersOff (U ∪ A) ω := by
  obtain ⟨x,hx,hA⟩ := h
  have he : ω ∈ Auxiliary558.clusterEvent U x A := hA.symm
  have hcl {y : Site} (hy : y ∉ U) (hya : y ∉ A) :
      cluster (closeAt U ω) y = cluster (closeAt (U ∪ A) ω) y := by
    simpa only [clusterOff_of_notMem hy,clusterOff_of_notMem
      (show y ∉ U ∪ A by simp [hy,hya])] using Auxiliary558.pt_out he hya
  ext B
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hn⟩
    have hya : y ∉ A := fun hm => hn ((cluster_eq_of_mem (show y ∈ cluster (closeAt U ω) x
      from hA ▸ (show y ∈ (A : Set Site) from hm))).trans hA.symm)
    exact ⟨y,by simp [hy,hya],hcl hy hya⟩
  · rintro ⟨y,hy,rfl⟩
    simp only [Finset.mem_union,not_or] at hy
    refine ⟨⟨y,hy.1,(hcl hy.1 hy.2).symm⟩,fun H => hy.2 ?_⟩
    exact Finset.mem_coe.mp (H ▸ mem_cluster_self _ _)

private theorem shape_indep (L : ℕ) (b : ℝ≥0) (U A B : Block) :
    percolationMeasure L b {ω | (A : Set Site) ∈ clustersOff U ω ∧
      (B : Set Site) ∈ clustersOff (U ∪ A) ω} =
      Auxiliary93.shapeProb L b U A * Auxiliary93.shapeProb L b (U ∪ A) B := by
  have hn (V : Block) (ω : Ω) : (∅ : Set Site) ∉ clustersOff V ω := by
    rintro ⟨x,_,he⟩
    exact Set.notMem_empty x (he.symm ▸ mem_cluster_self (closeAt V ω) x)
  obtain rfl | ha := A.eq_empty_or_nonempty
  · simp [hn]
  obtain rfl | hb := B.eq_empty_or_nonempty
  · simp [hn]
  rw [Auxiliary93.shapeProb,Auxiliary93.shapeProb,percolationMeasure_eq_bernoulliPi]
  exact Auxiliary150.bernoulli_inter _ (S := Auxiliary150.touching A \ Auxiliary150.touching U)
    (T := Auxiliary150.touching B \ Auxiliary150.touching (U ∪ A))
    (Set.disjoint_left.mpr fun _ h h' => h'.2 (Auxiliary150.touch_mono Finset.subset_union_right h.1))
    (Auxiliary150.atom_measurable U ⟨A,ha⟩) (Auxiliary150.atom_measurable (U ∪ A) ⟨B,hb⟩)
    (Auxiliary150.atom_determined U ⟨A,ha⟩) (Auxiliary150.atom_determined (U ∪ A) ⟨B,hb⟩)

private theorem shape_pair (L : ℕ) (b : ℝ≥0) (U A B : Block) (h : B ≠ A) :
    percolationMeasure L b {ω | (A : Set Site) ∈ clustersOff U ω ∧
      (B : Set Site) ∈ clustersOff U ω} =
      Auxiliary93.shapeProb L b U A * Auxiliary93.shapeProb L b (U ∪ A) B := by
  rw [← shape_indep]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  refine and_congr_right fun ha => ?_
  rw [← restClusters ha]
  exact (and_iff_left (fun e => h (Finset.coe_inj.mp e))).symm

private def sourceRow (L : ℕ) (b : ℝ≥0) (F A : Block) (c : Site) (k : ℕ) : ℂ :=
  T L b (F ∪ A) {c} (fun B => ((w L A B * sz A * sz B ^ k : ℝ) : ℂ))

private def sourceMoment (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (k : ℕ) : ℝ :=
  (T L b F {a} (fun A => sourceRow L b F A c k)).re

private theorem sourcePair_bound (hL : 1 ≤ L) (A B : Block) (k : ℕ) :
    ‖((w L A B * sz A * sz B ^ k : ℝ) : ℂ)‖ ≤ sz A ^ 2 * sz B ^ k := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul, norm_mul, norm_mul,
    Complex.norm_real (sz A), Real.norm_of_nonneg (Nat.cast_nonneg _),
    Complex.norm_real (sz B ^ k), Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), pow_two]
  gcongr
  exact wl hL A B

private theorem sourceRow_bound (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (F A : Block) (c : Site) (k : ℕ) :
    ‖sourceRow L b F A c k‖ ≤ M L t k * sz A ^ 2 := by
  simpa [sourceRow, sz, mul_comm] using
    (series hL ht hbt (F ∪ A) {c} (sq_nonneg (sz A)) (sourcePair_bound hL A · k)).2

private theorem sourceMoment_reg (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (F : Block) (a c : Site) (k : ℕ) :
    ContinuousOn (fun b => sourceMoment L b F a c k) (Iic t) ∧
      ∀ b ≤ t, |sourceMoment L b F a c k| ≤ M L t k * M L t 2 := by
  refine ⟨fun b hb => ?_, fun b hb => (Complex.abs_re_le_norm _).trans ?_⟩
  · have hv : Tendsto id (𝓝[Iic t] b) (𝓝 b) := tendsto_id'.2 nhdsWithin_le_nhds
    apply (Complex.continuous_re.tendsto _).comp
    refine vary ht hb hv self_mem_nhdsWithin F {a} (mp ..)
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hi A => sourceRow_bound hL ht hi F A c k)
      (fun A => sourceRow_bound hL ht hb F A c k) fun A => ?_
    exact vary ht hb hv self_mem_nhdsWithin (F ∪ A) {c} (sq_nonneg (sz A))
      (Eventually.of_forall fun _ B => sourcePair_bound hL A B k)
      (fun B => sourcePair_bound hL A B k) (fun _ => tendsto_const_nhds)
  · simpa [sz] using (series hL ht hb F {a} (mp L t k)
      (fun A => sourceRow_bound hL ht hb F A c k)).2

private def pairScalar (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A B : Block) : ℝ :=
  q L b F {a} A * q L b (F ∪ A) {c} B * w L A B

private theorem pairScalar_nonneg (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A B : Block) :
    0 ≤ pairScalar L b F a c A B :=
  mul_nonneg (mul_nonneg (qp ..) (qp ..)) ENNReal.toReal_nonneg

private theorem pairScalar_diag (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A : Block) :
    pairScalar L b F a c A A = 0 := by
  have hz : q L b (F ∪ A) {c} A = 0 := by
    by_contra h
    obtain ⟨hd,x,hx⟩ := valid h
    exact Finset.disjoint_left.mp hd hx (Finset.mem_union_right _ hx)
  simp [pairScalar, hz]

private theorem pairScalar_eq (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A B : Block)
    (h : B ≠ A) :
    ENNReal.ofReal (pairScalar L b F a c A B) =
      percolationMeasure L b {ω | (A : Set Site) ∈ clustersOff F ω ∧ (B : Set Site) ∈ clustersOff F ω} *
        ENNReal.ofReal (attachWeight L A a * attachWeight L B c) * mergeRate L A B := by
  have hw (u : Site) (X : Block) : w L {u} X = attachWeight L X u := by
    rw [ws, wsum, Finset.sum_singleton]
  have hn : mergeRate L A B ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (Auxiliary631.mergeRate_le_encard L A B)
  rw [shape_pair L b F A B h, pairScalar, q, q, hw, hw, p, p, w,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (attachWeight_nonneg ..))
      (mul_nonneg ENNReal.toReal_nonneg (attachWeight_nonneg ..))), ENNReal.ofReal_toReal hn]
  congr 1
  rw [mul_mul_mul_comm, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      (show Auxiliary93.shapeProb L b F A ≠ ⊤ from measure_ne_top _ _)
      (show Auxiliary93.shapeProb L b (F ∪ A) B ≠ ⊤ from measure_ne_top _ _))]

private theorem sourceMoment_series (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : Block) (a c : Site) (k : ℕ) :
    0 ≤ sourceMoment L b F a c k ∧
      ENNReal.ofReal (sourceMoment L b F a c k) =
        ∑' A : Block, ∑' B : Block, ENNReal.ofReal (pairScalar L b F a c A B * sz A * sz B ^ k) := by
  have hA := Complex.hasSum_re (series hL hb le_rfl F {a} (mp L b k)
    (fun A => sourceRow_bound hL hb le_rfl F A c k)).1
  have hB (A : Block) := (Complex.hasSum_re (series hL hb le_rfl (F ∪ A) {c}
    (sq_nonneg (sz A)) (sourcePair_bound hL A · k)).1).congr_fun
    (g := fun B => q L b (F ∪ A) {c} B * (w L A B * sz A * sz B ^ k))
    (by intro B; simp only [Complex.re_ofReal_mul, Complex.ofReal_re])
  have hNonneg (A : Block) : 0 ≤ (sourceRow L b F A c k).re := by
    rw [sourceRow, ← (hB A).tsum_eq]
    exact tsum_nonneg fun B => mul_nonneg (qp ..) (mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
  have hh := hA.congr_fun (g := fun A => q L b F {a} A * (sourceRow L b F A c k).re)
    (by intro A; simp)
  have hNN (A : Block) := mul_nonneg (qp L b F {a} A) (hNonneg A)
  unfold sourceMoment
  rw [← hh.tsum_eq]
  refine ⟨tsum_nonneg hNN, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg hNN hh.summable]
  refine tsum_congr fun A => ?_
  have hrow := (hB A).mul_left (q L b F {a} A)
  have he := hrow.congr_fun (g := fun B => pairScalar L b F a c A B * sz A * sz B ^ k)
    (by intro B; unfold pairScalar; ring)
  unfold sourceRow
  rw [← he.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ he.summable]
  exact fun B => mul_nonneg (mul_nonneg (pairScalar_nonneg ..) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)

private def sourceTest (vol : Bool) (p : ℕ × ℕ × Site) : ℝ :=
  if vol then p.2.1 else 1

private def sourceWeight (L : ℕ) (vol : Bool) (b : ℝ≥0) (F : Block) (a c : Site) : ℝ :=
  if vol then
    if F.Nonempty then sz F * sourceMoment L b F a c 1 + sourceMoment L b F a c 2 else 0
  else sourceMoment L b F a c 1

private theorem sourceWeight_reg (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (vol : Bool) (F : Block) (a c : Site) :
    ContinuousOn (fun b => sourceWeight L vol b F a c) (Iic t) ∧
    ∀ b ≤ t, |sourceWeight L vol b F a c| ≤
      (M L t 1 * M L t 2 + M L t 2 * M L t 2) * sz F ^ vol.toNat := by
  have h₁ := sourceMoment_reg hL ht F a c 1
  have h₂ := sourceMoment_reg hL ht F a c 2
  cases vol
  · refine ⟨h₁.1, fun b hb => (h₁.2 b hb).trans ?_⟩
    simpa using (le_add_of_nonneg_right (mul_nonneg (mp L t 2) (mp L t 2)) :
      M L t 1 * M L t 2 ≤ _)
  · by_cases hf : F.Nonempty
    · simp only [sourceWeight, ite_true, hf, Bool.toNat_true, pow_one]
      refine ⟨(h₁.1.const_mul _).add h₂.1, fun b hb => ?_⟩
      have hp : 1 ≤ sz F := by exact_mod_cast hf.card_pos
      have h₂b := (h₂.2 b hb).trans
        (le_mul_of_one_le_right (mul_nonneg (mp L t 2) (mp L t 2)) hp)
      calc
        _ ≤ sz F * (M L t 1 * M L t 2) + (M L t 2 * M L t 2) * sz F := by
          refine (abs_add_le ..).trans (add_le_add ?_ h₂b)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (h₁.2 b hb) (Nat.cast_nonneg _)
        _ = _ := by ring
    · simp [sourceWeight, Finset.not_nonempty_iff_eq_empty.mp hf, sz, continuousOn_const]

private theorem sourceWeight_nonneg (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (vol : Bool) (F : Block) (a c : Site) : 0 ≤ sourceWeight L vol b F a c := by
  unfold sourceWeight
  split
  · split
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sourceMoment_series hL hb F a c 1).1)
        (sourceMoment_series hL hb F a c 2).1
    · exact le_rfl
  · exact (sourceMoment_series hL hb F a c 1).1

private theorem sourceWeight_series (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (vol : Bool) (F : Block) (hF : F.Nonempty) (a c : Site) :
    ENNReal.ofReal (sourceWeight L vol b F a c) =
      ∑' A : Block, ∑' B : Block, ENNReal.ofReal (pairScalar L b F a c A B) *
        (A.card : ℝ≥0∞) * B.card * (if vol then (F.card : ℝ≥0∞) + B.card else 1) := by
  have hc (A B : Block) (k : ℕ) :
      ENNReal.ofReal (pairScalar L b F a c A B * sz A * sz B ^ k) =
        ENNReal.ofReal (pairScalar L b F a c A B) * A.card * (B.card : ℝ≥0∞) ^ k := by
    rw [ENNReal.ofReal_mul (mul_nonneg (pairScalar_nonneg ..) (Nat.cast_nonneg _)),
      ENNReal.ofReal_mul (pairScalar_nonneg ..)]
    simp [sz, ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  cases vol
  · simp only [sourceWeight, Bool.false_eq_true, ite_false, mul_one,
      (sourceMoment_series hL hb F a c 1).2]
    simp_rw [hc, pow_one]
  · simp only [sourceWeight, ite_true, hF]
    rw [ENNReal.ofReal_add
      (mul_nonneg (Nat.cast_nonneg _) (sourceMoment_series hL hb F a c 1).1)
      (sourceMoment_series hL hb F a c 2).1, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [sz, ENNReal.ofReal_natCast, (sourceMoment_series hL hb F a c 1).2,
      (sourceMoment_series hL hb F a c 2).2]
    simp_rw [hc, pow_one, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun A => tsum_congr fun B => ?_
    ring

private theorem cycleThree_pos (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (hp : 0 < b) :
    0 < cycleUnitU L b 3 := by
  rw [cycleUnitU_succ, cycleUnitU_two]
  have h₁ := Auxiliary243.flowG_pos hL hb
  have h₂ := chiReal_pos (show ENNReal.ofReal (b : ℝ) < criticalIntensity L from by simpa using hb)
  have h₃ := flowLambda_pos hL (NNReal.coe_pos.mpr hp)
    (show ENNReal.ofReal (b : ℝ) < criticalIntensity L from by simpa using hb)
  positivity

private theorem source_mix (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hp : 0 < b) (vol : Bool) (g : ℕ → ℝ≥0∞) :
    (∫⁻ p, ENNReal.ofReal (sourceTest vol p) * g p.1 ∂F18.sourceLaw L b) =
      ∫⁻ n, g n ∂markedLaw L b (fun F a c => (cycleUnitU L b 3)⁻¹ * sourceWeight L vol b F a c) := by
  unfold F18.sourceLaw markedLaw F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac]
  refine tsum_congr fun F => Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun c _ => tsum_congr fun N => congrArg (_ * ·) ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (cycleThree_pos hL hb hp).le),
    sourceWeight_series hL hb vol F ⟨a,ha⟩ a c]
  rw [mul_comm (ENNReal.ofReal ((cycleUnitU L b 3)⁻¹)), mul_assoc]
  simp_rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  let f (B : Block) := ENNReal.ofReal (pairScalar L b F a c A B) * A.card * B.card *
    (if vol then (F.card : ℝ≥0∞) + B.card else 1) * (ENNReal.ofReal ((cycleUnitU L b 3)⁻¹) * g N)
  calc
    _ = ∑' B : {B : Block // B ≠ A}, f B := by
      refine tsum_congr fun B => ?_
      dsimp only [f]
      rw [pairScalar_eq L b F a c A B B.property]
      have h (x y : Site) : ENNReal.ofReal (sourceTest vol (N, F.card + B.val.card, y - x)) =
          if vol then (F.card : ℝ≥0∞) + B.val.card else 1 := by
        cases vol
        · simp [sourceTest]
        · simp [sourceTest, Nat.cast_add, ENNReal.ofReal_add (Nat.cast_nonneg F.card)
            (Nat.cast_nonneg B.val.card)]
      simp only [h, Finset.sum_const, nsmul_eq_mul]
      cases vol <;> simp [mul_assoc, mul_left_comm, mul_comm]
    _ = ∑' B, f B := by
      refine (tsum_subtype {B | B ≠ A} f).trans (tsum_congr fun B => ?_)
      by_cases h : B = A <;> simp [h, f, pairScalar_diag]

private theorem sourceTests (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hbt : b ≤ t) (hp : 0 < b) (vol : Bool)
    {ψ : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hψ : ∀ n, |ψ n| ≤ D) :
    Integrable (fun p => sourceTest vol p * ψ p.1) (F18.sourceLaw L b) ∧
      cycleUnitU L b 3 * (∫ p, sourceTest vol p * ψ p.1 ∂F18.sourceLaw L b) =
        ∫ ω, seedObservable (sourceWeight L vol b) ψ ω ∂percolationMeasure L b := by
  have hb := subcrit hbt ht
  have hu := cycleThree_pos hL hb hp
  have hinv := (inv_pos.mpr hu).le
  let C := M L t 1 * M L t 2 + M L t 2 * M L t 2
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (mp ..) (mp ..)) (mul_nonneg (mp ..) (mp ..))
  have hW (F : Block) (a c : Site) := (sourceWeight_reg hL ht vol F a c).2 b hbt
  have hi := testMarked (d := vol.toNat) (j := 0) hb (mul_nonneg hinv hC) hD
    (fun F a c => mul_nonneg hinv (sourceWeight_nonneg hL hb vol F a c))
    (fun F a c => by rw [abs_mul, abs_of_nonneg hinv, mul_assoc]; exact mul_le_mul_of_nonneg_left (hW F a c) hinv)
    (fun n => by simpa using hψ n) (sourceTest vol) Prod.fst
    (fun p => by cases vol <;> simp [sourceTest]) (fun g _ => source_mix hL hb hp vol g)
  refine ⟨hi.1, ?_⟩
  have hlin (ω : Bond → Bool) :
      seedObservable (fun F a c => (cycleUnitU L b 3)⁻¹ * sourceWeight L vol b F a c) ψ ω =
        (cycleUnitU L b 3)⁻¹ * seedObservable (sourceWeight L vol b) ψ ω := by
    by_cases h : (cluster ω 0).Finite
    · obtain ⟨F,hF⟩ := h.exists_finset_coe
      simp only [seedObservable, weighted, ← hF, finLift_coe, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
    · simp [seedObservable, weighted, finLift, h]
  rw [hi.2]
  simp_rw [hlin, integral_const_mul, mul_inv_cancel_left₀ hu.ne']

end
end Z6.Auxiliary1049

namespace Z6
open Auxiliary1049
open Auxiliary545 (subcrit mp)

set_option linter.unusedVariables false in
/-- The cofinal finite bond restrictions and the common upper-intensity coupling give the lattice
derivatives and continuity of the tested terms. -/
theorem clock_generator_lattice_integral_identities_of_inputs
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
    let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
    let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
    let Hrhs (b : ℝ≥0) :=
      2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
        cycleUnitU L b 3 * clockCycleSource L b φ
    let Mrhs (b : ℝ≥0) :=
      3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
        flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
        cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
    let RH (b : ℝ) := derivWithin H (Set.Ici 0) b - Hrhs b.toNNReal
    let RM (b : ℝ) := derivWithin M (Set.Ici 0) b - Mrhs b.toNNReal
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ volumeMoment L β₂ m < ⊤ ∧
      (∀ β ∈ Set.Icc β₁ β₂,
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
        Integrable φ (clockMuZH L β + clockMuK L β) ∧
        Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
          (F18.sourceLaw L β) ∧
        DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
        DifferentiableAt ℝ H (β : ℝ) ∧ DifferentiableAt ℝ M (β : ℝ) ∧
        |H β| + |M β| + |2 * G * χ * H β| + |3 * G * χ * M β| +
          |switchingFactor L β * Hstep β| + |switchingFactor L β * Mstep β| +
          |cycleUnitU L β 3 * clockCycleSource L β φ| +
          |cycleUnitU L β 3 * ζ * clockVolumeSource L β φ| +
          |G * (volumeMoment L β 2).toReal * (1 + vRate L β / 3) * H β| +
          |RH β| + |RM β| ≤ C * (volumeMoment L β₂ m).toReal) ∧
      IntervalIntegrable H volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable M volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable (fun b : ℝ => Hrhs b.toNNReal) volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable (fun b : ℝ => Mrhs b.toNNReal) volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable RH volume (β₁ : ℝ) (β₂ : ℝ) ∧
      IntervalIntegrable RM volume (β₁ : ℝ) (β₂ : ℝ) ∧
      H β₂ - H β₁ = (∫ b in (β₁ : ℝ)..(β₂ : ℝ), Hrhs b.toNNReal + RH b) ∧
      M β₂ - M β₁ = (∫ b in (β₁ : ℝ)..(β₂ : ℝ), Mrhs b.toNNReal + RM b) := by
  intro H M Hstep Mstep Hrhs Mrhs RH RM
  obtain ⟨t, h₂t, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ₂
  obtain ⟨D, hD⟩ := hφ
  have hφb (n) : |φ n| ≤ D := hD (Set.mem_range_self n)
  have hD₀ := (abs_nonneg (φ 0)).trans (hφb 0)
  have htest (n) : |clockGeneratorTest φ n| ≤ (3*D) * (n : ℝ)^1 := by
    have hs : |∑ j ∈ Finset.range n, φ j| ≤ (n : ℝ) * D :=
      (Finset.abs_sum_le_sum_abs φ _).trans (by
        simpa using (Finset.sum_le_sum (s := Finset.range n) (fun j _ => hφb j)))
    unfold clockGeneratorTest
    refine (abs_add_le ..).trans ?_
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [pow_one, abs_mul, abs_of_nonneg hn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_left (hφb n) hn]
  let J := Icc (β₁ : ℝ) (β₂ : ℝ)
  let I := Ioo (0 : ℝ) (t : ℝ)
  have hj (x : ℝ) (hx : x ∈ J) : x ∈ I :=
    ⟨(NNReal.coe_pos.mpr hβ₁).trans_le hx.1, hx.2.trans_lt (by exact_mod_cast h₂t)⟩
  have hp (x : ℝ) (hx : x ∈ J) : 0 < x.toNNReal := Real.toNNReal_pos.mpr (hj x hx).1
  have hb (x : ℝ) (hx : x ∈ J) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from (hj x hx).2).le
  have hcrit (x : ℝ) (hx : x ∈ J) : ENNReal.ofReal x < criticalIntensity L := subcrit (hb x hx) ht
  have hco (x : ℝ) (hx : x ∈ J) : (x.toNNReal : ℝ) = x :=
    Real.coe_toNNReal _ (hj x hx).1.le
  have hmaps : MapsTo Real.toNNReal J (Iic t) := hb
  obtain ⟨hd, hdH, hdM⟩ := clockExpectationsC1 hL ht (j := 0) hD₀ (by simpa using hφb)
  have hH : ContinuousOn H J := fun x hx => (hd x (hj x hx)).1.continuousAt.continuousWithinAt
  have hM : ContinuousOn M J := fun x hx => (hd x (hj x hx)).2.continuousAt.continuousWithinAt
  have hs := clockTests_continuous hL ht (by positivity : 0 ≤ 3*D) htest
  have hsH := hs.1.comp continuous_real_toNNReal.continuousOn hmaps
  have hsM := hs.2.comp continuous_real_toNNReal.continuousOn hmaps
  have hG : ContinuousOn (flowG L) J := fun x hx =>
    (Auxiliary743.contAt_flowG (hj x hx).1 (hcrit x hx)).continuousWithinAt
  have hχ : ContinuousOn (chiReal L) J := fun x hx =>
    (Auxiliary743.contAt_chi (hj x hx).1 (hcrit x hx)).continuousWithinAt
  have hV : ContinuousOn (flowV L) J := fun x hx =>
    (Auxiliary645.differentiableAt_flowV (hj x hx).1 (hcrit x hx)).continuousAt.continuousWithinAt
  have hm₂ (x : ℝ) (hx : x ∈ J) : (volumeMoment L x.toNNReal 2).toReal =
      flowV L x * chiReal L x ^ 3 := by
    rw [volumeMoment_two, flowV, zetaReal]
    field_simp [(chiReal_pos (hcrit x hx)).ne']
  have hm : ContinuousOn (fun x : ℝ => (volumeMoment L x.toNNReal 2).toReal) J :=
    (hV.mul (hχ.pow 3)).congr hm₂
  have hv : ContinuousOn (vRate L) J := (Common.ParametricScore.flowRates_continuousOn hL).2.1.mono
    (show J ⊆ {x | 0 < x ∧ ENNReal.ofReal x < criticalIntensity L} from
      fun x hx => ⟨(hj x hx).1, hcrit x hx⟩)
  have ha : ContinuousOn (fun x : ℝ => switchingFactor L x.toNNReal) J := by
    apply ContinuousOn.congr (f := fun x : ℝ => entryJ L / (Real.exp (x * entryJ L) - 1))
    · exact continuousOn_const.div (by fun_prop) fun x hx =>
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (hj x hx).1 (entryJ_pos hL)))).ne'
    · intro x hx
      simp [switchingFactor, hco x hx]
  have hSrc (vol : Bool) := seedContinuous ht (d := vol.toNat) (j := 0)
    (add_nonneg (mul_nonneg (mp L t 1) (mp L t 2)) (mul_nonneg (mp L t 2) (mp L t 2)))
    hD₀ (fun _ h F a c => (sourceWeight_reg hL ht vol F a c).2 _ h)
    (fun F a c => (sourceWeight_reg hL ht vol F a c).1) (by simpa using hφb)
  have hC : ContinuousOn (fun x : ℝ => cycleUnitU L x.toNNReal 3 * clockCycleSource L x.toNNReal φ) J :=
    ((hSrc false).comp continuous_real_toNNReal.continuousOn hmaps).congr fun x hx => by
      simpa [clockCycleSource, sourceTest] using (sourceTests hL ht (hb x hx) (hp x hx) false hD₀ hφb).2
  have hVol (x : ℝ) (hx : x ∈ J) :
      (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L x * φ p.1) =
        fun p => (zetaReal L x)⁻¹ * (sourceTest true p * φ p.1) := by
    funext p
    simp only [sourceTest, ite_true, div_eq_mul_inv]
    ring
  have hz (x : ℝ) (hx : x ∈ J) : zetaReal L x ≠ 0 :=
    (zero_lt_one.trans_le (one_le_zetaReal (hcrit x hx))).ne'
  have hS : ContinuousOn (fun x : ℝ => cycleUnitU L x.toNNReal 3 *
      zetaReal L x.toNNReal * clockVolumeSource L x.toNNReal φ) J :=
    ((hSrc true).comp continuous_real_toNNReal.continuousOn hmaps).congr fun x hx => by
      rw [clockVolumeSource, hco x hx]
      change cycleUnitU L x.toNNReal 3 * zetaReal L x *
        (∫ p : ℕ × ℕ × Site, (p.2.1 : ℝ) / zetaReal L x * φ p.1 ∂F18.sourceLaw L x.toNNReal) = _
      rw [hVol x hx, integral_const_mul, mul_assoc, ← mul_assoc (zetaReal L x),
        mul_inv_cancel₀ (hz x hx), one_mul]
      exact (sourceTests hL ht (hb x hx) (hp x hx) true hD₀ hφb).2
  have hGH := (((continuousOn_const (c := (2 : ℝ))).mul hG).mul hχ).mul hH
  have hGM := (((continuousOn_const (c := (3 : ℝ))).mul hG).mul hχ).mul hM
  have hVH := ((hG.mul hm).mul ((continuousOn_const (c := (1 : ℝ))).add (hv.div_const (3 : ℝ)))).mul hH
  have liftJ {f : ℝ → ℝ} (hf : ContinuousOn f J) (g : ℝ≥0 → ℝ)
      (he : ∀ x ∈ J, g x.toNNReal = f x) : ContinuousOn (fun x => g x.toNNReal) J := hf.congr he
  have hhr := liftJ ((hGH.add (ha.mul hsH)).add hC) Hrhs fun x hx => by
    simp only [Hrhs, Hstep, Pi.add_apply, Pi.mul_apply, Function.comp_apply, hco x hx]
  have hmr := liftJ (((hGM.add (ha.mul hsM)).add hVH).add hS) Mrhs fun x hx => by
    simp only [Mrhs, Mstep, Pi.add_apply, Pi.mul_apply, Function.comp_apply, hco x hx]
  have hderH (x : ℝ) (hx : x ∈ J) : derivWithin H (Ici 0) x = deriv H x :=
    (hd x (hj x hx)).1.derivWithin (uniqueDiffOn_Ici 0 x (hj x hx).1.le)
  have hderM (x : ℝ) (hx : x ∈ J) : derivWithin M (Ici 0) x = deriv M x :=
    (hd x (hj x hx)).2.derivWithin (uniqueDiffOn_Ici 0 x (hj x hx).1.le)
  have hRH : ContinuousOn RH J := (((hdH.mono hj).congr hderH).sub hhr)
  have hRM : ContinuousOn RM J := (((hdM.mono hj).congr hderM).sub hmr)
  have hBase := ((hH.abs.add hM.abs).add hGH.abs).add hGM.abs
  have hForcing := ((((hBase.add (ha.mul hsH).abs).add (ha.mul hsM).abs).add hC.abs).add hS.abs).add hVH.abs
  have hBound := (hForcing.add hRH.abs).add hRM.abs
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hBound).bddAbove
  have h₂J : (β₂ : ℝ) ∈ J := ⟨by exact_mod_cast hβ₁₂, le_rfl⟩
  have hmPos : 0 < (volumeMoment L β₂ 2).toReal := by
    have hh := hm₂ β₂ h₂J
    rw [Real.toNNReal_coe] at hh
    rw [hh]
    exact mul_pos (flowV_pos (hcrit _ h₂J)) (pow_pos (chiReal_pos (hcrit _ h₂J)) _)
  let C := max B 1 / (volumeMoment L β₂ 2).toReal
  have hCm : C * (volumeMoment L β₂ 2).toReal = max B 1 := div_mul_cancel₀ _ hmPos.ne'
  have hJ : uIcc (β₁ : ℝ) (β₂ : ℝ) = J := uIcc_of_le (by exact_mod_cast hβ₁₂)
  have hInt {f : ℝ → ℝ} (hc : ContinuousOn f J) :
      IntervalIntegrable f volume (β₁ : ℝ) (β₂ : ℝ) :=
    (show ContinuousOn f (uIcc (β₁ : ℝ) (β₂ : ℝ)) from hJ.symm ▸ hc).intervalIntegrable
  have hmFin : volumeMoment L β₂ 2 < ⊤ := by
    obtain ⟨_, _, Dχ, hDχ⟩ := (h_subcritical_uniform_integrability L hL β₂ hβ₂).1
    have hχFin := (hDχ β₂ le_rfl).1.trans_lt ENNReal.ofReal_lt_top
    exact (volumeMoment_le_tree L β₂ (by decide : 1 ≤ 2)).trans_lt
      (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top hχFin))
  refine ⟨C, 2, div_pos (zero_lt_one.trans_le (le_max_right ..)) hmPos, hmFin,
    ?_, hInt hH, hInt hM, hInt hhr, hInt hmr, hInt hRH, hInt hRM, ?_, ?_⟩
  · intro b hb'
    have hbj : (b : ℝ) ∈ J := ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
    have hbt : b ≤ t := by simpa using hb (b : ℝ) hbj
    have hp' := hβ₁.trans_le hb'.1
    obtain ⟨⟨hIH,_⟩, ⟨hIZ,_⟩, ⟨hIK,_⟩⟩ := clockTests hL ht hbt (j := 0) hD₀ (by simpa using hφb)
    obtain ⟨⟨hIS,_⟩, ⟨hIZS,_⟩, ⟨hIKS,_⟩⟩ := clockTests hL ht hbt (by positivity : 0 ≤ 3*D) htest
    have hIC := (sourceTests hL ht hbt hp' false hD₀ hφb).1
    have hIV := ((sourceTests hL ht hbt hp' true hD₀ hφb).1.const_mul (zetaReal L b)⁻¹)
    change Integrable φ (clockMuH L b) ∧ _
    refine ⟨hIH, hIS, by simpa [sourceTest] using hIC, hIZ.add_measure hIK, hIZS.add_measure hIKS,
      by rw [hVol b hbj]; exact hIV,
      (Auxiliary645.differentiableAt_flowV (hj _ hbj).1 (hcrit _ hbj)).log (flowV_pos (hcrit _ hbj)).ne',
      (hd b (hj _ hbj)).1, (hd b (hj _ hbj)).2, ?_⟩
    rw [hCm]
    have hh := hB (Set.mem_image_of_mem _ hbj)
    refine le_trans ?_ (le_max_left B 1)
    simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Real.toNNReal_coe, Hstep, Mstep] using hh
  · rw [← intervalIntegral.integral_deriv_eq_sub (fun x hx => (hd x (hj x (hJ ▸ hx))).1)
      (hInt (hdH.mono hj))]
    exact intervalIntegral.integral_congr fun x hx => by simp only [RH, hderH x (hJ ▸ hx)]; ring
  · rw [← intervalIntegral.integral_deriv_eq_sub (fun x hx => (hd x (hj x (hJ ▸ hx))).2)
      (hInt (hdM.mono hj))]
    exact intervalIntegral.integral_congr fun x hx => by simp only [RM, hderM x (hJ ▸ hx)]; ring

end Z6
