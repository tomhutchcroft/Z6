module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
import all Z6.Common.FlowRatesContinuous
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Foundations.FourierMarkNorm
import Z6.Model.Monotonicity
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import Z6.Proofs.TwiceVolumeMarkedRatioProfileAux

/-! # Local regularity of the marked kernel transform (conditional on its two inputs) -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2421

private abbrev Site := Fin 6 → ℤ
private abbrev Freq := UnitAddTorus (Fin 6)

private noncomputable abbrev moment (L : ℕ) (x : ℝ) : ℝ :=
  (volumeMoment L x.toNNReal 2).toReal

private noncomputable abbrev coefficient (L : ℕ) (β : ℝ≥0) (z : Site) : ℝ :=
  (volumeMarkedTwoPoint L β z).toReal

private theorem coefficient_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (coefficient L β) ∧ ∑' z, coefficient L β z = moment L β := by
  have ht : ∑' z, volumeMarkedTwoPoint L β z ≠ ⊤ := by
    rw [Auxiliary75.volumeMarked_sum]
    exact (volumeMoment_lt_top hβ 2).ne
  refine ⟨ENNReal.summable_toReal ht, ?_⟩
  unfold coefficient
  rw [← ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top ht (le_tsum _ z)),
    Auxiliary75.volumeMarked_sum]
  simp only [moment, Real.toNNReal_coe]

private theorem coefficient_mono {L : ℕ} {β γ : ℝ≥0} (hβγ : β ≤ γ)
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    coefficient L β z ≤ coefficient L γ z := by
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top (by rw [Auxiliary75.volumeMarked_sum]; exact (volumeMoment_lt_top hγ 2).ne)
      (le_tsum (volumeMarkedTwoPoint L γ) z))
  simp only [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster z)]
  refine lintegral_cluster_mono L hβγ
    (Φ := {K : Set Site | z ∈ K}.indicator (fun K => (K.encard : ℝ≥0∞)))
    (Bridge.measurable_coe_encard.indicator (measurableSet_mem z)) ?_
  intro K K' h
  by_cases hz : z ∈ K
  · simpa [hz, h hz] using ENat.toENNReal_le.mpr (encard_le_encard h)
  · simp [hz]

private theorem one_le_moment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 1 ≤ moment L β := by
  rw [moment, Real.toNNReal_coe, volumeMoment_two]
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := one_le_chiReal hc
  rw [chiReal_coe] at hχ
  exact hχ.trans (ENNReal.toReal_mono (volumeSecondMoment_lt_top hβ).ne
    (susceptibility_le_volumeSecondMoment L β))

private noncomputable def numerator (L : ℕ) (β : ℝ≥0) (θ : Freq) : ℂ :=
  ∑' z, (coefficient L β z : ℂ) * mFourier z θ

private theorem summable_numerator {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    Summable (fun z => (coefficient L β z : ℂ) * mFourier z θ) :=
  (coefficient_sum hβ).1.of_norm_bounded fun z => by
    rw [norm_mul, Complex.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ z)

private theorem numerator_sub_le {L : ℕ} {β γ : ℝ≥0}
    (hβγ : β ≤ γ) (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    ‖numerator L γ θ - numerator L β θ‖ ≤ moment L γ - moment L β := by
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hβγ).trans_lt hγ
  have hs := (coefficient_sum hγ).1.sub (coefficient_sum hβ).1
  have hbound (z : Site) :
      ‖(coefficient L γ z : ℂ) * mFourier z θ - (coefficient L β z : ℂ) * mFourier z θ‖ ≤
        coefficient L γ z - coefficient L β z := by
    have hn := sub_nonneg.mpr (coefficient_mono hβγ hγ z)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_of_nonneg hn]
    exact mul_le_of_le_one_right hn (Auxiliary23.norm_mFourier_apply_le θ z)
  rw [numerator, numerator, ← (summable_numerator hγ θ).tsum_sub (summable_numerator hβ θ)]
  exact (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)).trans
    ((hs.of_nonneg_of_le (fun _ => norm_nonneg _) hbound).tsum_le_tsum hbound hs |>.trans_eq (by
      rw [(coefficient_sum hγ).1.tsum_sub (coefficient_sum hβ).1, (coefficient_sum hγ).2,
        (coefficient_sum hβ).2]))

private theorem numerator_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    numerator L β θ = (moment L β : ℂ) * markedKernelHat L β θ := by
  have h : moment L β ≠ 0 := (zero_lt_one.trans_le (one_le_moment hβ)).ne'
  rw [numerator, markedKernelHat, ← tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [markedKernel, smul_eq_mul, Complex.ofReal_div]
  have hm : (volumeMoment L β 2).toReal = moment L β := by
    simp only [moment, Real.toNNReal_coe]
  rw [hm, ← mul_assoc, mul_comm (_ : ℂ) (_ / _),
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)]

private theorem q_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    ‖(markedKernelHat L β θ).re‖ ≤ 1 := by
  have h (z : Site) : ‖(markedKernel L β z : ℂ) • mFourier z θ‖ ≤ markedKernel L β z := by
    have hz : 0 ≤ markedKernel L β z := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [norm_smul, Complex.norm_of_nonneg hz]
    exact mul_le_of_le_one_right hz (Auxiliary23.norm_mFourier_apply_le θ z)
  have hs := (Auxiliary75.marked_mass hβ).1
  have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) h
  calc
    _ ≤ ‖markedKernelHat L β θ‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' z, ‖(markedKernel L β z : ℂ) • mFourier z θ‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ 1 := (hs'.tsum_le_tsum h hs).trans_eq (Auxiliary75.marked_mass hβ).2

private theorem q_continuous {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (fun θ => (markedKernelHat L β θ).re) := by
  apply Complex.continuous_re.comp
  apply continuous_tsum (fun z => (continuous_const (y := (markedKernel L β z : ℂ))).smul
    (mFourier z).continuous) (Auxiliary75.marked_mass hβ).1
  intro z θ
  change ‖(markedKernel L β z : ℂ) • mFourier z θ‖ ≤ markedKernel L β z
  have hz : 0 ≤ markedKernel L β z := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [norm_smul, Complex.norm_of_nonneg hz]
  exact mul_le_of_le_one_right hz (Auxiliary23.norm_mFourier_apply_le θ z)

-- The increments of the unnormalized coefficients have one sign, so their sum
-- bounds the Fourier increment uniformly in frequency.
private theorem q_difference_ordered {L : ℕ} {β γ : ℝ≥0}
    (hβγ : β ≤ γ) (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    ‖(markedKernelHat L γ θ).re - (markedKernelHat L β θ).re‖ ≤
      2 * ‖moment L γ - moment L β‖ := by
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hβγ).trans_lt hγ
  let Q := fun β => (markedKernelHat L β θ).re
  let M := fun β : ℝ≥0 => moment L β
  have hn := numerator_sub_le hβγ hγ θ
  have hm : 0 ≤ M γ - M β := (norm_nonneg _).trans hn
  have hRe : ‖M γ * Q γ - M β * Q β‖ ≤ M γ - M β := by
    have h := (Complex.abs_re_le_norm (numerator L γ θ - numerator L β θ)).trans hn
    rwa [numerator_eq hγ, numerator_eq hβ, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul] at h
  calc
    ‖Q γ - Q β‖ ≤ M γ * ‖Q γ - Q β‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_moment hγ)
    _ = ‖(M γ * Q γ - M β * Q β) + (M β - M γ) * Q β‖ := by
      have hM : 0 ≤ M γ := zero_le_one.trans (one_le_moment hγ)
      calc
        M γ * ‖Q γ - Q β‖ = ‖M γ * (Q γ - Q β)‖ := by rw [norm_mul, Real.norm_of_nonneg hM]
        _ = _ := by congr 1; ring
    _ ≤ ‖M γ * Q γ - M β * Q β‖ + ‖(M β - M γ) * Q β‖ := norm_add_le _ _
    _ ≤ 2 * ‖M γ - M β‖ := by
      rw [norm_mul, norm_sub_rev (M β), Real.norm_of_nonneg hm]
      linarith [mul_le_of_le_one_right hm (q_bound hβ θ)]

private theorem q_lipschitz {L : ℕ} {s : Set ℝ} {C : ℝ≥0}
    (hs : s ⊆ Auxiliary929.subcriticalWindow L) (hM : LipschitzOnWith C (moment L) s) (θ : Freq) :
    LipschitzOnWith (2 * C) (fun x : ℝ => (markedKernelHat L x.toNNReal θ).re) s := by
  have haux (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
      ‖(markedKernelHat L y.toNNReal θ).re - (markedKernelHat L x.toNNReal θ).re‖ ≤
        2 * ‖moment L y - moment L x‖ := by
    simpa only [Real.coe_toNNReal x (hs hx).1.le, Real.coe_toNNReal y (hs hy).1.le] using
      q_difference_ordered (Real.toNNReal_mono hxy) (hs hy).2 θ
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hM.dist_le_mul x hx y hy) (by positivity))
  rw [dist_eq_norm]
  rcases le_total x y with hxy | hyx
  · simpa only [norm_sub_rev] using haux x y hx hy hxy
  · exact haux y x hy hx hyx
private theorem measurable_slice_deriv {F : ℝ → Freq → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : s ∈ 𝓝 x) (hx : x ∈ s) (hm : ∀ t ∈ s, Measurable (F t))
    (hd : ∀ θ, DifferentiableAt ℝ (fun t => F t θ) x) :
    Measurable (fun θ => deriv (fun t => F t θ) x) := by
  classical
  let G (t : ℝ) := if t ∈ s then F t else fun _ => 0
  have hG (t : ℝ) : Measurable (G t) := by
    by_cases ht : t ∈ s
    · simpa only [G, ite_eq_left ht] using hm t ht
    · simpa only [G, ite_eq_right ht] using (measurable_const (a := (0 : ℝ)))
  refine measurable_of_tendsto_metrizable' (𝓝[≠] x)
    (f := fun t θ => (t - x)⁻¹ * (G t θ - F x θ))
    (fun t => measurable_const.mul ((hG t).sub (hm x hx))) ?_
  apply tendsto_pi_nhds.mpr
  intro θ
  refine (hd θ).hasDerivAt.tendsto_slope.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hs] with t ht
  simp [G, ht, slope_def_module, smul_eq_mul]

end Auxiliary2421

set_option linter.unusedVariables false in
/-- Use the real transform and coefficients in `marked_energy_multiplier_flow`. The two-sided
intensity interval and a common bound for the transform and its derivative work for every
frequency. The derivative and coefficient measurability conclusions concern the base intensity. -/
theorem marked_kernel_hat_local_regularity_of_inputs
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
    (h_box_truncation : ∀ L : ℕ,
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
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
    let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
    let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
    ∃ η > (0 : ℝ), ∃ C : ℝ,
      (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η),
        0 < a ∧ ENNReal.ofReal a < criticalIntensity L) ∧
      (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η), ∀ θ : UnitAddTorus (Fin 6),
        HasDerivAt (fun x => q x θ) (deriv (fun x => q x θ) a) a ∧
        |q a θ| ≤ C ∧ |deriv (fun x => q x θ) a| ≤ C) ∧
      (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η), Measurable (q a)) ∧
      Measurable (fun θ => deriv (fun x => q x θ) (β : ℝ)) ∧
      Measurable c ∧ Measurable b := by
  intro q c b
  have hβr : (β : ℝ) ∈ Auxiliary929.subcriticalWindow L :=
    ⟨NNReal.coe_pos.mpr hβ0, by simpa using hβ⟩
  have hU := Auxiliary929.isOpen_set L
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hβr
  have hη : 0 < ε / 2 := half_pos hε
  have hsub : Icc ((β : ℝ) - ε / 2) ((β : ℝ) + ε / 2) ⊆ Auxiliary929.subcriticalWindow L := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hM : ContDiffOn ℝ 1 (Auxiliary2421.moment L) (Auxiliary929.subcriticalWindow L) :=
    (Auxiliary929.analytic_m2 L).contDiffOn_of_completeSpace
  obtain ⟨Cq, hCq⟩ := (hM.mono hsub).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hIoo : ∀ a ∈ Ioo ((β : ℝ) - ε / 2) ((β : ℝ) + ε / 2),
      a ∈ Auxiliary929.subcriticalWindow L ∧ Icc ((β : ℝ) - ε / 2) ((β : ℝ) + ε / 2) ∈ 𝓝 a :=
    fun a ha => ⟨hsub (Ioo_subset_Icc_self ha), Icc_mem_nhds ha.1 ha.2⟩
  have hdiff (a : ℝ) (ha : a ∈ Ioo ((β : ℝ) - ε / 2) ((β : ℝ) + ε / 2)) (θ : UnitAddTorus (Fin 6)) :
      DifferentiableAt ℝ (fun x => q x θ) a := by
    have hw := (hIoo a ha).1
    have hc : (a.toNNReal : ℝ≥0∞) < criticalIntensity L := by
      simpa [ENNReal.ofReal] using hw.2
    have := Auxiliary388.diff_marked hL hc (by rw [Real.coe_toNNReal a hw.1.le]; exact hw.1) θ
    rwa [Real.coe_toNNReal a hw.1.le] at this
  refine ⟨ε / 2, hη, max 1 (2 * (Cq : ℝ)), fun a ha => hIoo a ha |>.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha θ
    refine ⟨(hdiff a ha θ).hasDerivAt, ?_, ?_⟩
    · have hw := (hIoo a ha).1
      have hc : (a.toNNReal : ℝ≥0∞) < criticalIntensity L := by
        simpa [ENNReal.ofReal] using hw.2
      exact (Auxiliary2421.q_bound hc θ).trans (le_max_left _ _)
    · have hl := Auxiliary2421.q_lipschitz hsub hCq θ
      have := (hdiff a ha θ).hasDerivAt.le_of_lipschitzOn (hIoo a ha).2 hl
      exact (le_of_eq_of_le (Real.norm_eq_abs _) this).trans
        (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; exact le_max_right _ _)
  · intro a ha
    have hw := (hIoo a ha).1
    have hc : (a.toNNReal : ℝ≥0∞) < criticalIntensity L := by
      simpa [ENNReal.ofReal] using hw.2
    exact (Auxiliary2421.q_continuous hc).measurable
  · have hmem : (β : ℝ) ∈ Ioo ((β : ℝ) - ε / 2) ((β : ℝ) + ε / 2) :=
      ⟨by linarith, by linarith⟩
    refine Auxiliary2421.measurable_slice_deriv (s := Ioo ((β : ℝ) - ε / 2) ((β : ℝ) + ε / 2))
      (Ioo_mem_nhds hmem.1 hmem.2) hmem ?_ (hdiff _ hmem)
    intro a ha
    have hw := (hIoo a ha).1
    have hc : (a.toNNReal : ℝ≥0∞) < criticalIntensity L := by
      simpa [ENNReal.ofReal] using hw.2
    exact (Auxiliary2421.q_continuous hc).measurable
  · have hc : c = fun θ => (volumeBiasedComplex L β (fun _ K => ((finLift (fun A : Finset (Fin 6 → ℤ) =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2) K : ℝ) : ℂ))).re := by
      funext θ
      rw [volumeBiasedComplex_ofReal, Complex.ofReal_re]
    rw [hc]
    refine Complex.measurable_re.comp
      (Auxiliary2975.AlternatingMarkedTraceProfiles.measurable_vb L β
        (fun θ K => ((finLift (fun A : Finset (Fin 6 → ℤ) =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2) K : ℝ) : ℂ)) ?_)
    intro A
    simp only [finLift_coe]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul ((Auxiliary214.continuous_X A).norm.pow 2))).measurable
  · refine Complex.measurable_re.comp
      (Auxiliary2975.AlternatingMarkedTraceProfiles.measurable_vb L β
        (fun θ A => ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) *
          contactOperator L β (fourierMark θ) A) ?_)
    intro A
    simp only [Auxiliary214.encard_toReal_coe]
    exact (continuous_const.mul (Complex.continuous_conj.comp (Auxiliary214.continuous_X A))
      |>.mul (Auxiliary214.continuous_T hL hβ A)).measurable
