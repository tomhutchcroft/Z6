module

public import Z6.Foundations.FlowVariables
import Z6.Bridge.Moments

/-!
# Per-vertex cluster averages, volume moments, volume-biased law

**Finite volume.** On a finite vertex set `Λ` with a partition `π` into clusters, written as the
cluster map `x ↦ C x` (`x ∈ C x`, and `y ∈ C x → C y = C x`), the rerooting identity `∑_(A ∈ π)
F(A) = ∑_(x ∈ Λ) F(C x)/|C x|` holds pointwise; dividing by `|Λ|`
and integrating over the configuration, the per-vertex average `⟨F⟩ = |Λ|⁻¹ 𝔼 ∑_(A ∈ π) F(A)` is
`𝔼[F(K_U)/|K_U|]` for an independent uniform root `U`. These hold for
every cluster map, in particular for the open clusters of any configuration.

**Lattice.** On `ℤ⁶` the per-vertex average of a translation-invariant cluster function is `⟨F⟩ =
𝔼[F(K)/|K|]` (`clusterAverage`; its identification with the finite-box average is part of
`sec:foundations#box-to-lattice`). Here `m_k = 𝔼|K|^k` (`volumeMoment`) and the volume-biased law
`Ê F = 𝔼[|K| F(K)]/χ` (`volumeBiased`, and the real-valued `volumeBiasedReal`), with, on the
carrier `β < β_c` where `|K| < ∞` almost surely: `m_k = ⟨a^(k+1)⟩`, `m₁ = χ`, `m₂ = χ ζ`, `Ê F =
⟨a² F⟩/χ`, and `Ê Z = 1` for `Z_A = a/ζ`.

Cluster functions are `ℝ≥0∞`-valued for the bracket (`F(K)/|K|` with `|K| = ∞` would be undefined in
the paper; below `β_c` that event is null), and real-valued for `Ê`; the real identity `Ê F = ⟨a²
F⟩/χ` (`volumeBiasedReal_eq`) holds for every real `F`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

/-! ### Finite volume -/

section FiniteVolume

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

end FiniteVolume

/-! ### Lattice objects -/

/-- The per-vertex cluster average on the lattice, `⟨F⟩ = 𝔼[F(K)/|K|]`. -/
noncomputable def clusterAverage (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, F (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β

/-- The volume moment `m_k = 𝔼|K|^k`. -/
noncomputable def volumeMoment (L : ℕ) (β : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β

/-- The volume-biased expectation `Ê F = 𝔼[|K| F(K)]/χ` of a nonnegative cluster function. -/
noncomputable def volumeBiased (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L β) /
    susceptibility L β

/-- The per-vertex cluster average of a real cluster function, `⟨F⟩ = 𝔼[F(K)/|K|]`. -/
noncomputable def clusterAverageReal (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℝ) : ℝ :=
  ∫ ω, F (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal ∂percolationMeasure L β

/-- The volume-biased expectation `Ê F = 𝔼[|K| F(K)]/χ` of a real cluster function. -/
noncomputable def volumeBiasedReal (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℝ) : ℝ :=
  (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * F (cluster ω 0) ∂percolationMeasure L β) /
    chiReal L β

/-- `Z_A = a/ζ`, the normalized cluster volume. -/
noncomputable def normalizedVolume (L : ℕ) (β : ℝ≥0) (A : Set (Fin 6 → ℤ)) : ℝ :=
  ((A.encard : ℝ≥0∞)).toReal / zetaReal L β

/-! ### Identities -/

theorem measurable_encard_cluster :
    Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)

/-- Below `β_c` the cluster of the origin is finite almost surely. -/
theorem ae_encard_cluster_ne_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ :=
  (ae_lt_top measurable_encard_cluster (susceptibility_lt_top hβ).ne).mono fun _ h => h.ne

theorem volumeMoment_one (L : ℕ) (β : ℝ≥0) : volumeMoment L β 1 = susceptibility L β := by
  simp only [volumeMoment, pow_one, susceptibility]

theorem volumeMoment_two (L : ℕ) (β : ℝ≥0) : volumeMoment L β 2 = volumeSecondMoment L β :=
  rfl

theorem volumeMoment_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    volumeMoment L β k < ⊤ :=
  lintegral_encard_pow_lt_top hβ k

/-- `m₂ = χ ζ` (in `ℝ≥0∞`, `ζ = m₂/χ`). -/
theorem volumeMoment_two_eq_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeMoment L β 2 = susceptibility L β * (volumeSecondMoment L β / susceptibility L β) :=
  (ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hβ).ne).symm

/-- `m₂ = χ ζ` for the real values. -/
theorem volumeSecondMoment_toReal_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (volumeSecondMoment L β).toReal = chiReal L β * zetaReal L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  rw [zetaReal, mul_div_cancel₀ _ (chiReal_pos hβ').ne', Real.toNNReal_coe]

/-- `Ê F = ⟨a² F⟩/χ` for real cluster functions (no condition: both sides vanish where
`|K| = ∞`). -/
theorem volumeBiasedReal_eq (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℝ) :
    volumeBiasedReal L β F =
      clusterAverageReal L β (fun A => ((A.encard : ℝ≥0∞)).toReal ^ 2 * F A) / chiReal L β := by
  rw [volumeBiasedReal, clusterAverageReal]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rcases eq_or_ne (((cluster ω 0).encard : ℝ≥0∞)).toReal 0 with h | h
  · rw [h]
    simp
  · field_simp

/-- `Ê Z = 1` for `Z_A = a/ζ`. -/
theorem volumeBiasedReal_normalizedVolume {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L β (normalizedVolume L β) = 1 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hint : ∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 2 ∂percolationMeasure L β =
      (volumeSecondMoment L β).toReal := by
    simp_rw [← ENNReal.toReal_pow]
    exact integral_toReal (measurable_encard_cluster.pow_const 2).aemeasurable
      ((ae_encard_cluster_ne_top hβ).mono fun ω h => ENNReal.pow_lt_top h.lt_top)
  have hm : (volumeSecondMoment L β).toReal = chiReal L β * zetaReal L β :=
    volumeSecondMoment_toReal_eq hβ
  rw [volumeBiasedReal]
  simp_rw [normalizedVolume, mul_div_assoc', ← pow_two]
  rw [integral_div, hint, hm]
  field_simp

end Z6

end
