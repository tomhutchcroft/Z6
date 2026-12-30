module

public import Z6.Foundations.Rerooting
public import Mathlib.Logic.Function.DependsOn
import Z6.Bridge.Law

/-!
# Configuration-level brackets and the complex volume-biased expectation

Here a bracket argument is a function `F ω A` of the configuration `ω` and of a set of sites `A`,
evaluated at the root cluster `A = K_0(ω)`:

* `rootBracket`, `rootBracketReal`, `rootBracketComplex`: `⟨F⟩ = 𝔼[F(ω, K_0)/|K_0|]`, the lattice
  form of the per-vertex average `|Λ|⁻¹ 𝔼 ∑_(A ∈ π) F(A)` read from the root `0`; for a
  translation-covariant `F` (`F(ω shifted by x, A + x) = F(ω, A)`) this is the per-vertex average,
  exactly as for `clusterAverage`.
* `volumeBiasedConfig` (`ℝ≥0∞`) and `volumeBiasedComplex` (`ℂ`): `Ê F = 𝔼[|K_0| F(ω, K_0)]/χ`.

Conventions: an infinite root cluster contributes `0` to every bracket (`F/⊤ = 0` in `ℝ≥0∞`, `F/0 =
0` in `ℝ`, `ℂ`); this event is null below `β_c`. Above `β_c`, `χ = ∞` and the `ℝ≥0∞` expectation `Ê`
is `0`, the complex one divides by `chiReal = 0` and is `0`; the paper does not define these objects
there.

**Measurability of cluster functionals.** A function of the configuration that depends on finitely
many bonds is measurable, and so is a countable supremum of such functions. Below `β_c` every function `F ω (K_0 ω)` with `F · A`
measurable for each finite `A` is almost everywhere measurable, with no condition on the
dependence on `A` (`aemeasurable_comp_cluster`), since the root cluster is almost surely one of
countably many finite sets (`ae_eq_tsum_indicator_cluster`); in particular `𝔼 G(K_0) = ∑_A P(K_0 =
A) G(A)` over finite `A` (`lintegral_comp_cluster_eq_tsum`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

/-! ### Measurability of configuration functionals -/

theorem measurableSet_cluster_eq (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
    MeasurableSet {ω : Bond → Bool | cluster ω x = A} :=
  Bridge.measurable_cluster x (measurableSet_singleton A)

/-- Below `β_c` the root cluster is almost surely one of countably many finite sets, so every
functional of it is a countable sum of indicators. -/
theorem ae_eq_tsum_indicator_cluster {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (fun ω => F ω (cluster ω 0)) =ᵐ[percolationMeasure L β] fun ω =>
      ∑' A : Finset (Fin 6 → ℤ),
        {ω' : Bond → Bool | cluster ω' 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun ω' => F ω' (A : Set (Fin 6 → ℤ))) ω := by
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hω (by rw [h]; rfl)
  rw [tsum_eq_single hfin.toFinset]
  · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
    simp only [Set.Finite.coe_toFinset]
  · intro A hA
    refine Set.indicator_of_notMem (fun h => hA ?_) _
    simp only [Set.mem_ofPred_eq] at h
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h]

/-- **Cluster functionals are measurable below `β_c`.** If `F · A` is measurable for every
finite `A`, then `ω ↦ F ω (K_0 ω)` is almost everywhere measurable; nothing is assumed about
the dependence on `A`. -/
theorem aemeasurable_comp_cluster {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (hF : ∀ A : Finset (Fin 6 → ℤ), Measurable fun ω => F ω (A : Set (Fin 6 → ℤ))) :
    AEMeasurable (fun ω => F ω (cluster ω 0)) (percolationMeasure L β) :=
  (Measurable.tsum fun A => (hF A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable.congr
    (ae_eq_tsum_indicator_cluster hβ F).symm

/-- Every functional of the root cluster alone is almost everywhere measurable below `β_c`. -/
theorem aemeasurable_comp_cluster' {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    AEMeasurable (fun ω => G (cluster ω 0)) (percolationMeasure L β) :=
  aemeasurable_comp_cluster (F := fun _ A => G A) hβ fun _ => measurable_const

/-- `𝔼 G(K_0) = ∑_A P(K_0 = A) G(A)`, the sum over finite sets, below `β_c`. -/
theorem lintegral_comp_cluster_eq_tsum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, G (cluster ω 0) ∂percolationMeasure L β =
      ∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          G (A : Set (Fin 6 → ℤ)) := by
  rw [lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ fun _ A => G A),
    lintegral_tsum fun A => (measurable_const.indicator
      (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (measurableSet_cluster_eq 0 _), mul_comm]

/-! ### Configuration-level brackets -/

/-- **Root-anchored bracket** `⟨F⟩ = 𝔼[F(ω, K_0)/|K_0|]` for a function `F ω A` of the configuration
and of the root cluster. -/
noncomputable def rootBracket (L : ℕ) (β : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, F ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β

/-- The real root-anchored bracket `⟨F⟩ = 𝔼[F(ω, K_0)/|K_0|]`. -/
noncomputable def rootBracketReal (L : ℕ) (β : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ) : ℝ :=
  ∫ ω, F ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal ∂percolationMeasure L β

/-- The complex root-anchored bracket `⟨F⟩ = 𝔼[F(ω, K_0)/|K_0|]`. -/
noncomputable def rootBracketComplex (L : ℕ) (β : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℂ) : ℂ :=
  ∫ ω, F ω (cluster ω 0) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) ∂percolationMeasure L β

/-- The volume-biased expectation `Ê F = 𝔼[|K_0| F(ω, K_0)]/χ` of a nonnegative function of the
configuration and the root cluster. -/
noncomputable def volumeBiasedConfig (L : ℕ) (β : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F ω (cluster ω 0) ∂percolationMeasure L β) /
    susceptibility L β

noncomputable def volumeBiasedComplex (L : ℕ) (β : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℂ) : ℂ :=
  (∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F ω (cluster ω 0)
    ∂percolationMeasure L β) / (chiReal L β : ℂ)

/-! ### Agreement with the cluster-function objects -/

theorem volumeBiasedConfig_cluster (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiasedConfig L β (fun _ A => F A) = volumeBiased L β F :=
  rfl

theorem volumeBiasedComplex_ofReal (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℝ) :
    volumeBiasedComplex L β (fun _ A => (F A : ℂ)) = (volumeBiasedReal L β F : ℂ) := by
  rw [volumeBiasedComplex, volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

/-! ### Rerooting at configuration level -/

/-- `Ê F = ⟨a² F⟩/χ` for nonnegative configuration functionals, below `β_c`. -/
theorem volumeBiasedConfig_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiasedConfig L β F =
      rootBracket L β (fun ω A => (A.encard : ℝ≥0∞) ^ 2 * F ω A) / susceptibility L β := by
  rw [volumeBiasedConfig, rootBracket]
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  simp only
  rw [pow_two, mul_assoc, mul_comm (((cluster ω 0).encard : ℝ≥0∞)) (_ * F ω (cluster ω 0)),
    ENNReal.mul_div_cancel_right (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h]

end Z6

end
