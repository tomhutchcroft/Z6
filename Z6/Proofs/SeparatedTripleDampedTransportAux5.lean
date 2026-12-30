module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Foundations.Brackets
public import Z6.Foundations.Rerooting
public import Z6.Foundations.TwoPoint
import all Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Common.PairBracket
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-!
# Separated triples, damped transport: uniform bounds on the window

Bounds, uniform in the intensity below a fixed subcritical one, on the total count, the pair
bracket and the frequency integral, used for the finiteness of the damped integral.
-/

public section

open MeasureTheory UnitAddTorus
open Classical
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary427

theorem volumeMoment_mono (L : ℕ) {b b' : ℝ≥0} (h : b ≤ b') (k : ℕ) :
    volumeMoment L b k ≤ volumeMoment L b' k :=
  lintegral_cluster_mono L h (Φ := fun K => (K.encard : ℝ≥0∞) ^ k)
    (Bridge.measurable_coe_encard.pow_const k) fun _ _ hKK' => by
      dsimp only
      gcongr

private theorem lintegral_psi_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ ω, Auxiliary243.Psi L ω ∂percolationMeasure L b ≤ volumeMoment L b 3 * susceptibility L b := by
  let μ := percolationMeasure L b
  have hm : ∀ A : Finset (Fin 6 → ℤ), Measurable
      ({η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Auxiliary243.Qrow L A ω)) := fun A =>
    (measurable_const.mul (Auxiliary243.measurable_qrow L A)).indicator (measurableSet_cluster_eq 0 _)
  have h1 : ∫⁻ ω, Auxiliary243.Psi L ω ∂μ = ∑' A : Finset (Fin 6 → ℤ), ∫⁻ ω,
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Auxiliary243.Qrow L A ω) ω ∂μ := by
    unfold Auxiliary243.Psi
    exact lintegral_tsum fun A => (hm A).aemeasurable
  have h2 : ∀ A : Finset (Fin 6 → ℤ), ∫⁻ ω,
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Auxiliary243.Qrow L A ω) ω ∂μ ≤
      ∫⁻ ω, {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ := by
    intro A
    rw [Auxiliary243.term_eq, lintegral_indicator_const (measurableSet_cluster_eq 0 _)]
    have := Auxiliary49.attachMoment_one_le hL b A
    calc ((A.card : ℝ≥0∞) ^ 2 * attachMoment L b A 1) *
          μ {η | cluster η 0 = (A : Set (Fin 6 → ℤ))}
        ≤ ((A.card : ℝ≥0∞) ^ 2 * (A.card * susceptibility L b)) *
          μ {η | cluster η 0 = (A : Set (Fin 6 → ℤ))} := by gcongr
      _ = _ := by ring
  have h3 : ∑' A : Finset (Fin 6 → ℤ), ∫⁻ ω,
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ =
      ∫⁻ ω, ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ := by
    symm
    exact lintegral_tsum fun A =>
      (measurable_const.indicator (measurableSet_cluster_eq 0 _)).aemeasurable
  have h4 : ∫⁻ ω, ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ =
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 3 * susceptibility L b ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
    have hfin : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hω (by rw [htop]; rfl)
    obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (Fin 6 → ℤ), cluster ω 0 = (A₀ : Set (Fin 6 → ℤ)) :=
      ⟨hfin.toFinset, (Set.Finite.coe_toFinset hfin).symm⟩
    have hcard : ((cluster ω 0).encard : ℝ≥0∞) = (A₀.card : ℝ≥0∞) := by
      rw [hA₀, Set.encard_coe_eq_coe_finsetCard]
      simp
    rw [tsum_eq_single A₀]
    · rw [Set.indicator_of_mem (by simpa using hA₀), hcard]
    · intro A hA'
      refine Set.indicator_of_notMem (fun h => hA' ?_) _
      simp only [Set.mem_ofPred_eq] at h
      rw [← Finset.coe_inj, ← hA₀, h]
  have h5 : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 3 * susceptibility L b ∂μ =
      volumeMoment L b 3 * susceptibility L b := by
    rw [lintegral_mul_const _ (measurable_encard_cluster.pow_const 3)]
    rfl
  rw [h1]
  exact (tsum_le_tsum h2).trans (h3.le.trans (h4.le.trans h5.le))

/-- The numerator of the total count, bounded uniformly below a subcritical intensity. -/
theorem total_num_le {L : ℕ} (hL : 1 ≤ L) {βy b β : ℝ≥0} (hyb : βy ≤ b) (hbβ : b ≤ β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ p, (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (fun e => p.1 e || p.2 e) ∧
          B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞) *
          ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          mergeRate L (cluster (fun e => p.1 e || p.2 e) 0) B ^ 3) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)
      ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy)) ≤
      volumeMoment L β 3 * susceptibility L β := by
  have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.2 hbβ).trans_lt hβ
  have hmap := Auxiliary59.superposition_law L βy b hyb
  have hae : ∀ᵐ p ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy)),
      ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞) ≠ ⊤ := by
    refine ae_of_ae_map (p := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤)
      Auxiliary243.measurable_late.aemeasurable ?_
    rw [hmap]
    exact ae_encard_cluster_ne_top hb
  calc _ = ∫⁻ p, Auxiliary243.Phi L (fun e => p.1 e || p.2 e)
        ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy)) := rfl
    _ ≤ ∫⁻ p, Auxiliary243.Psi L (fun e => p.1 e || p.2 e)
        ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with p hp
        exact Auxiliary243.phi_le hL _ hp
    _ = ∫⁻ ω, Auxiliary243.Psi L ω ∂percolationMeasure L b := by
        rw [← hmap, lintegral_map (Auxiliary243.measurable_psi L) Auxiliary243.measurable_late]
    _ ≤ volumeMoment L b 3 * susceptibility L b := lintegral_psi_le hL hb
    _ ≤ volumeMoment L β 3 * susceptibility L β :=
        mul_le_mul' (volumeMoment_mono L hbβ 3) (susceptibility_mono L hbβ)

theorem mergeRate_le_encard {L : ℕ} (hL : 1 ≤ L) (A B : Set (Fin 6 → ℤ)) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  by_cases hA : A.Finite
  · have h := Auxiliary243.mergeRate_le_card hL hA.toFinset B
    rw [hA.coe_toFinset] at h
    refine h.trans (le_of_eq ?_)
    conv_rhs => rw [← hA.coe_toFinset]
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp
  · rw [Set.Infinite.encard_eq hA]
    exact le_top

/-- The pair bracket, bounded by the square of the second volume moment. -/
theorem pair_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (c₁ c₂ : ℝ≥0∞) :
    rootBracket L b (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
          (mergeRate L A B / c₁ * (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / c₂))) ≤
      volumeMoment L b 2 * volumeMoment L b 2 * (c₁⁻¹ * c₂⁻¹) := by
  let f : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun A => (A.encard : ℝ≥0∞) * (c₁⁻¹ * c₂⁻¹)
  have hpt : rootBracket L b (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
          (mergeRate L A B / c₁ * (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / c₂))) ≤
      rootBracket L b (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ 2 * mergeRate L A B *
          f A) := by
    unfold rootBracket
    refine lintegral_mono fun ω => ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
    have hW := mergeRate_le_encard hL (cluster ω 0) B.1
    simp only [f, div_eq_mul_inv]
    calc _ = (cluster ω 0).encard * (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L (cluster ω 0) B *
          (mergeRate L (cluster ω 0) B * (c₁⁻¹ * c₂⁻¹)) := by ring
      _ ≤ _ := by gcongr
  refine hpt.trans ?_
  rw [Common.PairBracket.pairBracket_pow_first hb 2 f]
  calc _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 *
        (volumeMoment L b 2 * (c₁⁻¹ * c₂⁻¹)) ∂percolationMeasure L b := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
        have hfin : (cluster ω 0).Finite := by
          rw [← Set.encard_ne_top_iff]
          intro htop
          exact hω (by rw [htop]; rfl)
        obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (Fin 6 → ℤ), cluster ω 0 = (A₀ : Set (Fin 6 → ℤ)) :=
          ⟨hfin.toFinset, (Set.Finite.coe_toFinset hfin).symm⟩
        have hcard : ((cluster ω 0).encard : ℝ≥0∞) = (A₀.card : ℝ≥0∞) := by
          rw [hA₀, Set.encard_coe_eq_coe_finsetCard]
          simp
        simp only [f]
        rw [hcard, hA₀, finLift_coe]
        have := Auxiliary49.attachMoment_le hL b A₀ 2
        calc attachMoment L b A₀ 2 * ((A₀.card : ℝ≥0∞) * (c₁⁻¹ * c₂⁻¹))
            ≤ (A₀.card * volumeMoment L b 2) * ((A₀.card : ℝ≥0∞) * (c₁⁻¹ * c₂⁻¹)) := by
              gcongr
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_mul_const _ (measurable_encard_cluster.pow_const 2), ← mul_assoc]
        rfl

theorem norm_interactionHat_le {L : ℕ} (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    ‖∑' z, (interaction L z : ℂ) * mFourier z θ‖ ≤ 1 := by
  have hn (z : Fin 6 → ℤ) : ‖(interaction L z : ℂ) * mFourier z θ‖ ≤ interaction L z := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L z)]
    have h1 : ‖mFourier z θ‖ ≤ 1 := by
      have := (mFourier z).norm_coe_le_norm θ
      rwa [mFourier_norm] at this
    exact mul_le_of_le_one_right (Bridge.interaction_nonneg L z) h1
  have hs : Summable fun z => ‖(interaction L z : ℂ) * mFourier z θ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn (Bridge.summable_interaction L)
  calc _ ≤ ∑' z, ‖(interaction L z : ℂ) * mFourier z θ‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' z, interaction L z := hs.tsum_le_tsum hn (Bridge.summable_interaction L)
    _ = 1 := by
        rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]

theorem norm_markedKernelHat_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) : ‖markedKernelHat L b θ‖ ≤ 1 := by
  obtain ⟨hsum, hone⟩ := Auxiliary75.marked_mass hb
  have hq (x : Fin 6 → ℤ) : 0 ≤ markedKernel L b x :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hn (x : Fin 6 → ℤ) : ‖(markedKernel L b x : ℂ) • mFourier x θ‖ ≤ markedKernel L b x := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hq x)]
    have h1 : ‖mFourier x θ‖ ≤ 1 := by
      have := (mFourier x).norm_coe_le_norm θ
      rwa [mFourier_norm] at this
    exact mul_le_of_le_one_right (hq x) h1
  have hs : Summable fun x => ‖(markedKernel L b x : ℂ) • mFourier x θ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hsum
  calc _ ≤ ∑' x, ‖(markedKernel L b x : ℂ) • mFourier x θ‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' x, markedKernel L b x := hs.tsum_le_tsum hn hsum
    _ = 1 := hone

/-- The frequency integral is at most `ξ⁶`. -/
theorem freq_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ θ : UnitAddTorus (Fin 6),
      (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b ≤
      ENNReal.ofReal (corrLength L b ^ 6) := by
  calc _ ≤ ∫⁻ _ : UnitAddTorus (Fin 6), 1 ∂nuMeasure L b := by
        refine lintegral_mono fun θ => ?_
        have h1 : (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ≤ 1 := by
          rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
          exact norm_interactionHat_le hL θ
        have h2 : ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ≤ 1 := by
          refine ENNReal.ofReal_le_one.2 ?_
          have h3 := (Complex.abs_re_le_norm (markedKernelHat L b θ)).trans
            (norm_markedKernelHat_le hb θ)
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) h3
        calc _ ≤ (1 : ℝ≥0∞) ^ 2 * 1 := by gcongr
          _ = 1 := by norm_num
    _ = _ := by rw [lintegral_one, nuMeasure_univ]

end Auxiliary427

end Z6
