module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import PercLib.Probability.Coupling.Monotone
import PercLib.Percolation.Bond.Intensity

/-! Intensity monotonicity of monotone configuration functionals, the volume-biased expectation as a
sum over finite shapes, the rooted law of a shape functional, and crude bounds on the attachment
weight and the constant-test exploration rate. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2098

/-- Expectations of monotone measurable configuration functionals increase with the
intensity (monotone coupling of the Bernoulli products). -/
theorem lintegral_mono_intensity (L : ℕ) {b b' : ℝ≥0} (h : b ≤ b')
    {F : (Bond → Bool) → ℝ≥0∞} (hF : Measurable F) (hmono : Monotone F) :
    ∫⁻ ω, F ω ∂percolationMeasure L b ≤ ∫⁻ ω, F ω ∂percolationMeasure L b' := by
  have htm : Monotone Bridge.toBondConfig := by
    intro ω ω' hω e
    by_cases he : e.1 ∈ ω
    · have h1 : Bridge.toBondConfig ω' e = true := (Bridge.toBondConfig_apply _ _).2 (hω he)
      rw [h1]
      exact le_top
    · have h0 : Bridge.toBondConfig ω e = false := by
        simpa [Bridge.toBondConfig] using he
      rw [h0]
      exact bot_le
  rw [Bridge.percolationMeasure_eq_map, Bridge.percolationMeasure_eq_map,
    lintegral_map hF Bridge.measurable_toBondConfig,
    lintegral_map hF Bridge.measurable_toBondConfig]
  exact PercLib.Probability.lintegral_prodBernoulli_mono _ _
    (fun e => PercLib.Percolation.Bond.intensityProfile_mono _ h e)
    (hF.comp Bridge.measurable_toBondConfig) (hmono.comp htm)

/-- The deleted two-point function increases with the intensity. -/
theorem twoPointOff_mono (L : ℕ) {b b' : ℝ≥0} (h : b ≤ b') (A : Finset (Fin 6 → ℤ))
    (i v : Fin 6 → ℤ) : twoPointOff L b A i v ≤ twoPointOff L b' A i v := by
  have hm : MeasurableSet {ω : Bond → Bool | v ∈ clusterOff A ω i} :=
    Auxiliary47.measurable_clusterOff' A i (measurableSet_mem v)
  have heq (c : ℝ≥0) : twoPointOff L c A i v =
      ∫⁻ ω, {ω : Bond → Bool | v ∈ clusterOff A ω i}.indicator 1 ω
        ∂percolationMeasure L c := by
    rw [lintegral_indicator_one hm]
    rfl
  rw [heq, heq]
  refine lintegral_mono_intensity L h (measurable_one.indicator hm) ?_
  intro ω ω' hω
  by_cases h1 : ω ∈ {ω : Bond → Bool | v ∈ clusterOff A ω i}
  · have h2 : ω' ∈ {ω : Bond → Bool | v ∈ clusterOff A ω i} := by
      simp only [Set.mem_ofPred_eq, clusterOff] at h1 ⊢
      exact ⟨h1.1, monotone_clusterOff A i hω h1.2⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    exact le_rfl
  · rw [Set.indicator_of_notMem h1]
    exact zero_le

/-- Deleted cluster moments are bounded by the full moments at a larger intensity. -/
theorem offMoment_pow_le (L : ℕ) {b b' : ℝ≥0} (h : b ≤ b') (A : Finset (Fin 6 → ℤ))
    (i : Fin 6 → ℤ) (n : ℕ) :
    ∫⁻ ω, ((clusterOff A ω i).encard : ℝ≥0∞) ^ n ∂percolationMeasure L b ≤
      volumeMoment L b' n := by
  have hF : Measurable fun ω : Bond → Bool => ((clusterOff A ω i).encard : ℝ≥0∞) ^ n :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A i)).pow_const n
  have hmono : Monotone fun ω : Bond → Bool => ((clusterOff A ω i).encard : ℝ≥0∞) ^ n := by
    intro ω ω' hω
    refine pow_le_pow_left' (ENat.toENNReal_le.2 (Set.encard_le_encard ?_)) n
    intro y hy
    simp only [clusterOff, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨hy.1, monotone_clusterOff A i hω hy.2⟩
  refine (lintegral_mono_intensity L h hF hmono).trans ?_
  have h0 := lintegral_cluster_add L b' 0 i (fun K => ((K.encard : ℝ≥0∞) ^ n))
  simp only [zero_add, (add_left_injective i).encard_image] at h0
  unfold volumeMoment
  rw [← h0]
  refine lintegral_mono fun ω => pow_le_pow_left' (ENat.toENNReal_le.2
    (Set.encard_le_encard (Auxiliary47.clusterOff_subset_cluster A ω i))) n

/-- The volume-biased expectation as a sum over finite shapes. -/
theorem vb_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β F = (∑' A : Finset (Fin 6 → ℤ),
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        ((((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) * F A)) / susceptibility L β := by
  unfold volumeBiased
  rw [lintegral_comp_cluster_eq_tsum hβ (fun A => ((A.encard : ℝ≥0∞)) * F A)]

theorem vb_mono {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F F' : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A : Finset (Fin 6 → ℤ), F A ≤ F' A) :
    volumeBiased L β F ≤ volumeBiased L β F' := by
  rw [vb_eq hβ, vb_eq hβ]
  gcongr with A
  exact h A

theorem vb_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F F' : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => F A + F' A) = volumeBiased L β F + volumeBiased L β F' := by
  rw [vb_eq hβ, vb_eq hβ, vb_eq hβ, ← ENNReal.add_div, ← tsum_add]
  congr 1
  exact tsum_congr fun A => by ring

theorem vb_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ≥0∞) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => c * F A) = c * volumeBiased L β F := by
  rw [vb_eq hβ, vb_eq hβ, mul_div_assoc', ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun A => by ring

/-- The rooted law of a shape functional is its volume-biased expectation. -/
theorem rooted_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ p, f p.1 ∂rootedLaw L β = volumeBiased L β f := by
  rw [lintegral_rootedLaw, vb_eq hβ]
  congr 1
  exact tsum_congr fun A => by rw [ENNReal.tsum_set_const (s := (A : Set (Fin 6 → ℤ))) (f (A : Set (Fin 6 → ℤ)))]

/-- The constant test sums to the cluster volume. -/
theorem testedSum_one (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    testedSum (fun _ => 1) C w = (C.encard : ℝ≥0∞) := by
  unfold testedSum
  rw [ENNReal.tsum_set_const, mul_one]

/-- The total attachment weight of a finite shape is at most its size. -/
theorem attach_sum_le {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin 6 → ℤ)) :
    (∑' i : {i : Fin 6 → ℤ // i ∉ A}, ENNReal.ofReal (attachWeight L A i)) ≤ A.card := by
  have h1 (i : Fin 6 → ℤ) : ENNReal.ofReal (attachWeight L A i) =
      ∑ a ∈ A, ENNReal.ofReal (interaction L (i - a)) := by
    rw [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg _ _)]
  have h2 (a : Fin 6 → ℤ) : ∑' i, ENNReal.ofReal (interaction L (i - a)) = 1 := by
    have h := (Equiv.subRight a).tsum_eq (fun j => ENNReal.ofReal (interaction L j))
    simp only [Equiv.subRight_apply] at h
    rw [h, ← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (attachWeight L A i) :=
      CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable
    _ = ∑ a ∈ A, ∑' i, ENNReal.ofReal (interaction L (i - a)) := by
      simp_rw [h1]
      exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = A.card := by simp [h2]

/-- The constant-test exploration rate of a finite shape is at most its size times the
susceptibility. -/
theorem explore_le {L : ℕ} (hL : 1 ≤ L) (b : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (w : Fin 6 → ℤ) :
    explorationRate L b (fun _ => 1) (A : Set (Fin 6 → ℤ)) w ≤
      (A.card : ℝ≥0∞) * susceptibility L b := by
  unfold explorationRate
  rw [finLift_coe]
  calc
    _ ≤ ∑' i : {i : Fin 6 → ℤ // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
        susceptibility L b := by
      gcongr with i
      simp only [mul_one]
      rw [← Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
      exact Auxiliary47.offMoment_one_le_susceptibility L b A i
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (attach_sum_le hL A) (zero_le)

/-- The constant-test exploration rate at the terminal intensity is the first attachment
moment. -/
theorem attach_eq (L : ℕ) (b : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    attachMoment L b A 1 = explorationRate L b (fun _ => 1) (A : Set (Fin 6 → ℤ)) w := by
  unfold explorationRate attachMoment
  rw [finLift_coe]
  refine tsum_congr fun i => ?_
  simp only [mul_one]
  rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff]

/-- A rooted-law norm bound from a bound on the corresponding moment. -/
theorem norm_le_of_moment {L : ℕ} {β : ℝ≥0} {f : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞}
    {p : ℕ} (hp : 1 ≤ p) {Mv : ℝ≥0∞}
    (h : ∫⁻ q, f q ^ p ∂rootedLaw L β ≤ Mv ^ p) :
    eLpNorm f (ENNReal.ofReal (p : ℝ)) (rootedLaw L β) ≤ Mv := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Auxiliary343.eLpNorm_enn_eq f (Auxiliary343.aestronglyMeasurable_rootedLaw _ _ _) hp']
  simp only [ENNReal.rpow_natCast]
  calc
    _ ≤ (Mv ^ p) ^ (1 / (p : ℝ)) := ENNReal.rpow_le_rpow h (by positivity)
    _ = Mv := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hp'.ne',
        ENNReal.rpow_one]

/-- A finite volume is its normalized volume times `ζ`. -/
theorem enc_eq {ζ : ℝ} (hζ : 0 < ζ) (A : Finset (Fin 6 → ℤ)) :
    (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) =
      ENNReal.ofReal ζ * ENNReal.ofReal
        ((((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)).toReal / ζ) := by
  rw [← ENNReal.ofReal_mul hζ.le, mul_div_cancel₀ _ hζ.ne', ENNReal.ofReal_toReal]
  simp [Set.encard_coe_eq_coe_finsetCard]

/-- The deleted source block on `[l, z]` built from an intensity path `B`. -/
@[expose] noncomputable def blockInt (L : ℕ) (x l z : ℝ) (B : ℝ → ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (i v : Fin 6 → ℤ) : ℝ :=
  ∫ y in l..z,
    Real.exp (∫ r in y..x, (if (twoPointOff L (B r) A i v).toReal = 0 then 0
      else min ((Real.log (1 / flowLambda L (B r)) ^ 2)⁻¹)
        (r * sigmaOff L (B r) A i v / (twoPointOff L (B r) A i v).toReal)) / r) *
    (sigmaOff L (B y) A i v - (if (twoPointOff L (B y) A i v).toReal = 0 then 0
      else min ((Real.log (1 / flowLambda L (B y)) ^ 2)⁻¹)
        (y * sigmaOff L (B y) A i v / (twoPointOff L (B y) A i v).toReal)) *
      (twoPointOff L (B y) A i v).toReal / y)

/-- The block only sees the path on the window. -/
theorem blockInt_congr {L : ℕ} {x x₀ l z : ℝ} {B₁ B₂ : ℝ → ℝ≥0}
    (h : ∀ y ∈ Set.Icc x₀ x, B₁ y = B₂ y) (hl : x₀ ≤ l) (hlz : l ≤ z) (hzx : z ≤ x)
    (A : Finset (Fin 6 → ℤ)) (i v : Fin 6 → ℤ) :
    blockInt L x l z B₁ A i v = blockInt L x l z B₂ A i v := by
  unfold blockInt
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hlz] at hy
  have hy' : y ∈ Set.Icc x₀ x := ⟨hl.trans hy.1, hy.2.trans hzx⟩
  have hin : (∫ r in y..x, (if (twoPointOff L (B₁ r) A i v).toReal = 0 then 0
      else min ((Real.log (1 / flowLambda L (B₁ r)) ^ 2)⁻¹)
        (r * sigmaOff L (B₁ r) A i v / (twoPointOff L (B₁ r) A i v).toReal)) / r) =
      ∫ r in y..x, (if (twoPointOff L (B₂ r) A i v).toReal = 0 then 0
      else min ((Real.log (1 / flowLambda L (B₂ r)) ^ 2)⁻¹)
        (r * sigmaOff L (B₂ r) A i v / (twoPointOff L (B₂ r) A i v).toReal)) / r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hy'.2] at hr
    have hr' : r ∈ Set.Icc x₀ x := ⟨hy'.1.trans hr.1, hr.2⟩
    simp only [h r hr']
  rw [hin, h y hy']

end Auxiliary2098
end Z6
