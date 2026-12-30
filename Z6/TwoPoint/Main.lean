module

public import Z6.TwoPoint.Defs
public import Z6.Statements.MassiveProfile
public import Z6.TwoPoint.Main.Assembly

/-!
# Main: integration in time and the main theorem

The derivative of the rescaled two-point function is compared with the smoothed kernel and
integrated over a window about the time `T(r)`. The file ends with the theorems in public library definitions only.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

/-- Source: `tp:crude`. -/
theorem differential :
    ∀ᶠ L : ℕ in atTop, ∃ a : ℝ, 0 < a ∧ ∀ α ∈ Ioo (0 : ℝ) a,
    ∃ C c η t₁ r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ 1 ≤ t₁ ∧ 6 ≤ r₁ ∧
    ∀ N ≥ t₁, ∀ t ∈ Icc t₁ N, ∀ x : Pt, r₁ ≤ rad x →
      let ρ := rad x / len L t
      let main := unitFactor L t (rad x) * smoothKernelH (t^(-α)) ρ
      0 ≤ main ∧ main ≤ C * envelope η c ρ ∧
        |deriv (relTau L x) t - main| ≤ C * supRel L N * t^(-η) * envelope η c ρ := by
  exact Main.differential_proof

/-- Source: `tp:upper`. -/
theorem upper :
    ∀ᶠ L : ℕ in atTop, ∃ C c η t₁ r₁ : ℝ,
      0 < C ∧ 0 < c ∧ 0 < η ∧ 1 ≤ t₁ ∧ 6 ≤ r₁ ∧
      (∀ t ≥ t₁, ∀ x : Pt, 2 ≤ rad x →
        relTau L x t ≤ C * Real.exp (-c * (rad x / len L t))) ∧
      (∀ βc : ℝ≥0, criticalIntensity L = βc → ∀ u ≥ t₁, ∀ x : Pt, r₁ ≤ rad x →
        tau L βc x / gaugeU (rad x) - relTau L x u ∈ Icc 0 (C * (rad x / len L u)^η)) := by
  filter_upwards [Main.eventually_all] with L ⟨βc, cG, cS, C, c, η, t₁, r₁, H, hU, _, _⟩
  refine ⟨C, c, η, t₁, r₁, hU.hC, hU.hc, hU.hη, hU.ht₁, hU.hr₁, hU.bound, fun b hb => ?_⟩
  rw [H.unique hb]
  exact hU.crit

/-- Source: `tp:integrate`. -/
theorem uniformAdditive :
    ∀ᶠ L : ℕ in atTop, ∀ βc : ℝ≥0, criticalIntensity L = βc → AdditiveForm L βc := by
  filter_upwards [Main.eventually_all] with L ⟨βc, cG, cS, C, c, η, t₁, r₁, H, _, hA, _⟩ b hb
  rw [H.unique hb]
  exact hA

/-- Source: `main:two-point`. -/
theorem core :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      (∃ cS : ℝ, SAmplitude L βc cS) ∧
      (∀ᶠ r : ℝ in atTop, ∃! t : ℝ, 0 < t ∧ len L t = r) ∧
      AdditiveForm L βc ∧ RelativeForm L βc ∧ UniformBounds L βc ∧
      ∀ cS : ℝ, SAmplitude L βc cS → CriticalForm L βc cS := by
  obtain ⟨L₀, h⟩ := eventually_atTop.1 Main.eventually_all
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨βc, cG, cS, C, c, η, t₁, r₁, H, -, hA, hB⟩ := h L hL
  exact ⟨βc, H.crit, H.pos, ⟨cS, H.amp⟩, H.hit_uniq, hA, Main.relative_of_additive hA, hB,
    fun c hc => H.critical hA hc⟩

/-- The pointwise two-point function in six dimensions, stated with public library definitions only.

For every sufficiently large range `L` the critical intensity `β_c` is finite and positive, and
there is a constant `c_S > 0` with the following properties. Here `τ_β(x)` is the probability that
`0` and `x` are connected, `|x|` is the Euclidean norm, `χ` is the susceptibility, and `ξ(β)` is
the correlation length, the root mean square displacement `(χ⁻¹ 𝔼 ∑_{x ∈ K} |x|²)^{1/2}`.

* Amplitude: `ξ² / χ ~ c_S (log χ)^{-1/21}` as `β` increases to `β_c`. This is the last clause of
  `Z6.logarithmic_corrections`, and it determines `c_S`. So `c_S` is the constant of that theorem;
  see `amplitude_unique` and `same_amplitude` in `Z6.TwoPoint.Corollaries`.
* Criticality: `τ_{β_c}(x) ~ 3 · 2^{1/21} / (π³ c_S) · |x|^{-4} (log |x|)^{1/21}` as `|x| → ∞`.
* Below criticality: `c_S |x|⁴ (2 log |x|)^{-1/21} τ_β(x)` differs from `massiveProfile (|x| /
  ξ(β))` by an error which tends to zero as `|x| → ∞`, uniformly over `0 < β < β_c`.
* Bounds: for all `|x| ≥ 2` the critical two-point function lies between two multiples of
  `|x|^{-4} (log |x|)^{1/21}`. For `0 < β < β_c` the upper bound holds with the additional factor
  `(1 + 1/ξ(β))^{-c |x|}`, which is exponentially small when `|x|` is much larger than `ξ(β)`.

The constants `c` and `C` depend on `L` only. Source: `main:two-point`. -/
theorem two_point_function_clean :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cS : ℝ, 0 < cS ∧
        let τ : ℝ≥0 → (Fin 6 → ℤ) → ℝ := fun β x => (percolationMeasure L β).real {ω | x ∈ cluster ω 0}
        let r : (Fin 6 → ℤ) → ℝ := fun x => Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)
        let ξ : ℝ≥0 → ℝ := fun β =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)
        -- `c_S` is the amplitude of `S = ξ²/χ`
        (fun β : ℝ≥0 => ξ β ^ 2 / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) ∧
        -- criticality
        (fun x => τ βc x) ~[cofinite] (fun x =>
          3 * 2 ^ (1 / 21 : ℝ) / (Real.pi ^ 3 * cS) * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4) ∧
        -- uniformly below criticality
        (∀ ε > 0, ∃ R : ℝ, 2 ≤ R ∧ ∀ x, R ≤ r x → ∀ β : ℝ≥0, 0 < β → β < βc →
          |cS * r x ^ 4 / (2 * Real.log (r x)) ^ (1 / 21 : ℝ) * τ β x
            - massiveProfile (r x / ξ β)| < ε) ∧
        -- bounds
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, 2 ≤ r x →
          c * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4 ≤ τ βc x ∧
          τ βc x ≤ C * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4 ∧
          ∀ β : ℝ≥0, 0 < β → β < βc →
            τ β x ≤ C * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4 * (1 + (ξ β)⁻¹) ^ (-c * r x) := by
  obtain ⟨L₀, h⟩ := eventually_atTop.1 Main.eventually_all
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨βc, cG, cS, -, -, -, -, -, H, -, hA, c, C, hc, hC, hB⟩ := h L hL
  refine ⟨βc, H.crit, H.pos, cS, H.cS_pos, ?_⟩
  simp only [Main.rad_eq_sqrt, Main.corrLength_eq_sqrt]
  have h2 : (1 : ℝ) ≤ 2 ^ (1 / 21 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  refine ⟨H.amp_public, H.crit_equiv hA, ?_, c, C * 2 ^ (1 / 21 : ℝ), hc, by positivity, ?_⟩
  · intro ε hε
    obtain ⟨R, hR, h1⟩ := H.explicit hA ε hε
    refine ⟨R, hR, fun x hx β hβ hβc => ?_⟩
    have h3 := h1 x hx β hβc.le
    have hs : (β : ℝ≥0∞) ≠ criticalIntensity L := by
      rw [H.crit]
      exact (ENNReal.coe_lt_coe.2 hβc).ne
    rw [radialProfile, ite_eq_right hβ.ne', scaledRadius, ite_eq_right hs] at h3
    rw [massiveProfile, Main.profileF_eq]
    exact h3
  · intro x hx
    obtain ⟨h1, h3⟩ := hB x hx
    have hr : 0 < rad x := by linarith
    have hl : 0 ≤ Real.log (rad x) ^ (1 / 21 : ℝ) / rad x ^ 4 :=
      div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
    rw [Main.gaugeU_eq hx] at h1
    have e1 : ∀ K : ℝ, K * Real.log (rad x) ^ (1 / 21 : ℝ) / rad x ^ 4 =
        K * (Real.log (rad x) ^ (1 / 21 : ℝ) / rad x ^ 4) := fun K => by ring
    simp only [e1]
    refine ⟨le_trans ?_ h1, ?_, fun β hβ hβc => ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hl h2) hc.le
    · have h4 := h3 βc le_rfl
      rw [decayFactor, ite_eq_right H.pos.ne', H.crit, Main.gaugeU_eq hx] at h4
      simp only [ite_true, mul_one] at h4
      rw [mul_assoc]
      exact h4
    · have h4 := h3 β hβc.le
      have hs : (β : ℝ≥0∞) ≠ criticalIntensity L := by
        rw [H.crit]
        exact (ENNReal.coe_lt_coe.2 hβc).ne
      rw [decayFactor, ite_eq_right hβ.ne', ite_eq_right hs, Main.gaugeU_eq hx] at h4
      rw [mul_assoc C]
      exact h4

/-- The public definition of the profile agrees with the heat kernel integral `profileF`. -/
theorem massiveProfile_eq (z : ℝ) : massiveProfile z = profileF z := Main.profileF_eq z

/-- The relative form of the main theorem, stated with public library definitions only. For every
bound `B`, the ratio of `c_S |x|⁴ (2 log |x|)^{-1/21} τ_β(x)` to `massiveProfile (|x| / ξ(β))`
tends to one as `|x| → ∞`, uniformly over `0 < β < β_c` with `|x| ≤ B ξ(β)`. The constant `c_S` is
the one of `two_point_function_clean` and of `Z6.logarithmic_corrections`. Source: `main:two-point`.
-/
theorem two_point_function_relative :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cS : ℝ, 0 < cS ∧
        let τ : ℝ≥0 → (Fin 6 → ℤ) → ℝ := fun β x => (percolationMeasure L β).real {ω | x ∈ cluster ω 0}
        let r : (Fin 6 → ℤ) → ℝ := fun x => Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)
        let ξ : ℝ≥0 → ℝ := fun β =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)
        (fun β : ℝ≥0 => ξ β ^ 2 / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) ∧
        ∀ B ε : ℝ, 0 < B → 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ x, R ≤ r x →
          ∀ β : ℝ≥0, 0 < β → β < βc → r x / ξ β ≤ B →
            |cS * r x ^ 4 / (2 * Real.log (r x)) ^ (1 / 21 : ℝ) * τ β x
              / massiveProfile (r x / ξ β) - 1| < ε := by
  obtain ⟨L₀, h⟩ := two_point_function_clean
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨βc, hc, hp, cS, hS, hamp, -, hu, -⟩ := h L hL
  refine ⟨βc, hc, hp, cS, hS, hamp, fun B ε hB hε => ?_⟩
  have hF : 0 < profileF B := heatInverse.2.2.1 B
  obtain ⟨R, hR, h1⟩ := hu (ε * profileF B) (by positivity)
  refine ⟨R, hR, fun x hx β hβ hβc hr => ?_⟩
  have h2 := h1 x hx β hβ hβc
  have h3 : profileF B ≤ massiveProfile (Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2) /
      Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) := by
    rw [massiveProfile_eq]
    exact Main.profileF_anti (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hr
  have h4 := hF.trans_le h3
  rw [div_sub_one h4.ne', abs_div, abs_of_pos h4, div_lt_iff₀ h4]
  exact h2.trans_le (by gcongr)

end Z6.TwoPoint
end
