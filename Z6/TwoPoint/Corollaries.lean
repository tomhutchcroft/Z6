module

public import Z6.TwoPoint.Main
public import Z6.Statements.LogarithmicCorrections

/-!
# Consequences of the main theorem

* `amplitude_unique`, `same_amplitude`: the constant `c_S` of `two_point_function_clean` is unique,
  and it is the constant `c_S` of `Z6.logarithmic_corrections`.
* `massiveProfile_zero`, `integrableOn_massiveProfile`, `continuous_massiveProfile`,
  `massiveProfile_pos`, `massiveProfile_neg`, `antitoneOn_massiveProfile`,
  `tendsto_massiveProfile`: the profile.
* `critical_limit`: the critical statement as a limit along all sites.
* `two_point_function_zero`: the case `β = 0`, which the main theorem leaves out.
* `decayFactor_le_exp`, `two_point_function_exp_decay`: exponential decay on the scale of the
  correlation length, as in the remark after `main:two-point`.
* `moments_finite`, `hitTime_genuine`: no quantity in the statements takes a default value.

The statements use public library definitions and `massiveProfile` only, except those of
`decayFactor_le_exp`, which is elementary, and `hitTime_genuine`, which concerns the definitions
behind `core`.
-/

public section
open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint

/-! ### The amplitude -/

/-- The flow time `log χ` tends to infinity as the intensity increases to criticality. -/
theorem tendsto_log_susceptibility {L : ℕ} (hL : 1 ≤ L) {βc : ℝ≥0}
    (hc : criticalIntensity L = βc) :
    Tendsto (fun β : ℝ≥0 => Real.log (susceptibility L β).toReal) (𝓝[<] βc) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have h0 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
  obtain ⟨hs, ht⟩ := intAt_spec hL h0
  have hb : intAt L (max M 0) < βc := by
    rw [Subcritical, hc] at hs
    exact ENNReal.coe_lt_coe.1 hs
  filter_upwards [Ioo_mem_nhdsLT hb] with β hβ
  have hβs : Subcritical L β := by
    rw [Subcritical, hc]
    exact ENNReal.coe_lt_coe.2 hβ.2
  have h1 := flowTime_lt hL hβs hβ.1
  rw [ht, flowTime_coe] at h1
  exact (le_max_left M 0).trans h1.le

/-- The amplitude is unique: at most one constant satisfies the first clause of
`two_point_function_clean`. -/
theorem amplitude_unique {L : ℕ} (hL : 1 ≤ L) {βc : ℝ≥0} (hc : criticalIntensity L = βc)
    (hp : 0 < βc) {f : ℝ≥0 → ℝ} {c c' : ℝ} (h0 : 0 < c) (h0' : 0 < c')
    (h : f ~[𝓝[<] βc] fun β => c * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ))
    (h' : f ~[𝓝[<] βc] fun β => c' * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) :
    c = c' := by
  have : (𝓝[<] βc).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
  have h1 := h.symm.trans h'
  have hz : ∀ᶠ β in 𝓝[<] βc, 0 < Real.log (susceptibility L β).toReal :=
    (tendsto_log_susceptibility hL hc).eventually_gt_atTop 0
  have h2 := (isEquivalent_iff_tendsto_one (by
    filter_upwards [hz] with β hβ; positivity)).1 h1
  have h3 : Tendsto (fun _ : ℝ≥0 => c / c') (𝓝[<] βc) (𝓝 1) := by
    refine h2.congr' ?_
    filter_upwards [hz] with β hβ
    simp only [Pi.div_apply]
    have : Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  field_simp at h4
  linarith

/-- The constant of the main theorem is the constant `c_S` of `Z6.logarithmic_corrections`. If `c`
satisfies the last clause of that theorem, in the same form, then the critical and the uniform
asymptotics of `two_point_function_clean` hold with `c`. -/
theorem same_amplitude :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ βc : ℝ≥0, criticalIntensity L = βc → ∀ c : ℝ, 0 < c →
      (fun β : ℝ≥0 => (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
          (susceptibility L β).toReal)
        ~[𝓝[<] βc] (fun β => c * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) →
      let τ : ℝ≥0 → (Fin 6 → ℤ) → ℝ := fun β x =>
        (percolationMeasure L β).real {ω | x ∈ cluster ω 0}
      let r : (Fin 6 → ℤ) → ℝ := fun x => Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)
      let ξ : ℝ≥0 → ℝ := fun β =>
        Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)
      (fun x => τ βc x) ~[cofinite] (fun x =>
        3 * 2 ^ (1 / 21 : ℝ) / (Real.pi ^ 3 * c) * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4) ∧
      ∀ ε > 0, ∃ R : ℝ, 2 ≤ R ∧ ∀ x, R ≤ r x → ∀ β : ℝ≥0, 0 < β → β < βc →
        |c * r x ^ 4 / (2 * Real.log (r x)) ^ (1 / 21 : ℝ) * τ β x
          - massiveProfile (r x / ξ β)| < ε := by
  obtain ⟨L₀, h⟩ := two_point_function_clean
  refine ⟨max L₀ 1, fun L hL βc hc c h0 hamp => ?_⟩
  obtain ⟨βc', hc', hp, cS, hS, h1, h2, h3, -⟩ := h L ((le_max_left _ _).trans hL)
  have e : βc = βc' := by rw [hc] at hc'; exact ENNReal.coe_inj.1 hc'
  subst e
  have h4 : (fun β : ℝ≥0 => (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
      (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) := by
    refine h1.congr_left (Eventually.of_forall fun β => ?_)
    simp only
    rw [Real.sq_sqrt (by positivity)]
  rw [amplitude_unique ((le_max_right _ _).trans hL) hc hp h0 hS hamp h4]
  exact ⟨h2, h3⟩

/-! ### The massive profile -/

/-- The value of the profile at zero, which gives the critical amplitude. -/
theorem massiveProfile_zero : massiveProfile 0 = 3 / Real.pi ^ 3 := by
  rw [massiveProfile_eq]; exact heatInverse.1

/-- The integral defining the profile converges for every `z`, including `z = 0`. -/
theorem integrableOn_massiveProfile (z : ℝ) : IntegrableOn
    (fun s : ℝ => s ^ (-3 : ℤ) * Real.exp (-3 / s - z ^ 2 * s)) (Set.Ioi 0) := by
  by_contra h
  have h1 := massiveProfile_eq z
  rw [massiveProfile, integral_undef h, mul_zero] at h1
  exact (heatInverse.2.2.1 z).ne h1

/-- The profile is continuous. -/
theorem continuous_massiveProfile : Continuous massiveProfile := by
  rw [show massiveProfile = profileF from funext massiveProfile_eq]
  exact heatInverse.2.1

/-- The profile is positive. -/
theorem massiveProfile_pos (z : ℝ) : 0 < massiveProfile z := by
  rw [massiveProfile_eq]; exact heatInverse.2.2.1 z

/-- The profile is even. -/
theorem massiveProfile_neg (z : ℝ) : massiveProfile (-z) = massiveProfile z := by
  simp only [massiveProfile, neg_sq]

/-- The profile is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_massiveProfile : AntitoneOn massiveProfile (Set.Ici 0) := by
  rw [show massiveProfile = profileF from funext massiveProfile_eq]
  exact heatInverse.2.2.2.1

/-- The profile tends to zero at infinity. -/
theorem tendsto_massiveProfile : Tendsto massiveProfile atTop (𝓝 0) := by
  rw [show massiveProfile = profileF from funext massiveProfile_eq]
  exact heatInverse.2.2.2.2.1

/-! ### Criticality -/

/-- The critical statement as a limit: `τ_{β_c}(x) |x|⁴ / (log |x|)^{1/21}` tends to
`3 · 2^{1/21} / (π³ c_S)` along all sites, with `c_S` as in `two_point_function_clean`. -/
theorem critical_limit :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cS : ℝ, 0 < cS ∧
        (fun β : ℝ≥0 => (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
            (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) ∧
        Tendsto (fun x : Fin 6 → ℤ => (percolationMeasure L βc).real {ω | x ∈ cluster ω 0} *
            Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 4 /
              Real.log (Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)) ^ (1 / 21 : ℝ))
          cofinite (𝓝 (3 * 2 ^ (1 / 21 : ℝ) / (Real.pi ^ 3 * cS))) := by
  obtain ⟨L₀, h⟩ := two_point_function_clean
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨βc, hc, hp, cS, hS, h1, h2, -⟩ := h L hL
  refine ⟨βc, hc, hp, cS, hS, ?_, ?_⟩
  · refine h1.congr_left (Eventually.of_forall fun β => ?_)
    simp only
    rw [Real.sq_sqrt (by positivity)]
  simp only [Main.rad_eq_sqrt] at h2 ⊢
  set K := 3 * 2 ^ (1 / 21 : ℝ) / (Real.pi ^ 3 * cS) with hK
  have hK0 : 0 < K := by positivity
  have hr := Main.rad_cofinite.eventually_ge_atTop 2
  have hz : ∀ᶠ x : Fin 6 → ℤ in cofinite,
      K * Real.log (rad x) ^ (1 / 21 : ℝ) / rad x ^ 4 ≠ 0 := by
    filter_upwards [hr] with x hx
    have h1 : 0 < rad x := by linarith
    have h2 : 0 < Real.log (rad x) := Real.log_pos (by linarith)
    positivity
  have h3 := ((isEquivalent_iff_tendsto_one hz).1 h2).const_mul K
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [hr] with x hx
  have h1 : 0 < rad x := by linarith
  have h2 : 0 < Real.log (rad x) := Real.log_pos (by linarith)
  have h3 : Real.log (rad x) ^ (1 / 21 : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

/-! ### The case `β = 0` and exponential decay -/

/-- At `β = 0` the two-point function vanishes off the origin. -/
theorem two_point_function_zero {L : ℕ} (hL : 1 ≤ L) {x : Fin 6 → ℤ} (hx : x ≠ 0) :
    (percolationMeasure L 0).real {ω | x ∈ cluster ω 0} = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h := Model.twoPoint_le_pow hL 0 1 x ⟨i, by
    have := abs_pos.2 hi
    push_cast
    linarith⟩
  have h0 : twoPoint L 0 x = 0 := by simpa using h
  have h1 : (percolationMeasure L 0).real {ω | x ∈ cluster ω 0} = (twoPoint L 0 x).toReal := rfl
  rw [h1, h0, ENNReal.toReal_zero]

/-- If the correlation length is at least one, the decay factor of the main theorem is at most
`e^{-c r / (2 ξ)}`. -/
theorem decayFactor_le_exp {ξ c r : ℝ} (hξ : 1 ≤ ξ) (hc : 0 < c) (hr : 0 ≤ r) :
    (1 + ξ⁻¹) ^ (-c * r) ≤ Real.exp (-c * r / (2 * ξ)) := by
  have h0 : 0 < ξ := by linarith
  have hi : ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hξ
  have hp : 0 < ξ⁻¹ := inv_pos.2 h0
  have h1 : 0 < 1 + ξ⁻¹ := by linarith
  have h2 : ξ⁻¹ / 2 ≤ Real.log (1 + ξ⁻¹) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
    have h4 : 1 - (1 + ξ⁻¹)⁻¹ = ξ⁻¹ / (1 + ξ⁻¹) := by field_simp; ring
    rw [h4]
    exact div_le_div_of_nonneg_left hp.le h1 (by linarith)
  rw [Real.rpow_def_of_pos h1, Real.exp_le_exp]
  have h5 : -c * r / (2 * ξ) = -(c * r) * (ξ⁻¹ / 2) := by field_simp
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le hr)]

/-- Exponential decay on the scale of the correlation length, uniformly over subcritical intensities
with `ξ ≥ 1`. Source: the remark after `main:two-point`. -/
theorem two_point_function_exp_decay :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
        let τ : ℝ≥0 → (Fin 6 → ℤ) → ℝ := fun β x =>
          (percolationMeasure L β).real {ω | x ∈ cluster ω 0}
        let r : (Fin 6 → ℤ) → ℝ := fun x => Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)
        let ξ : ℝ≥0 → ℝ := fun β =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, 2 ≤ r x → ∀ β : ℝ≥0, 0 < β → β < βc → 1 ≤ ξ β →
          τ β x ≤ C * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4 *
            Real.exp (-c * r x / (2 * ξ β)) := by
  obtain ⟨L₀, h⟩ := two_point_function_clean
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨βc, hc, hp, cS, -, -, -, -, c, C, hc0, hC, h1⟩ := h L hL
  refine ⟨βc, hc, hp, c, C, hc0, hC, fun x hx β hβ hβc hξ => ?_⟩
  refine ((h1 x hx).2.2 β hβ hβc).trans ?_
  refine mul_le_mul_of_nonneg_left (decayFactor_le_exp hξ hc0 (by linarith)) ?_
  have h2 := Real.log_nonneg (by linarith : 1 ≤ Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2))
  positivity

/-! ### No default values -/

/-- Below criticality the susceptibility and the spatial second moment are finite, and the
correlation length is positive. So no real quotient in the main theorem takes a default value. -/
theorem moments_finite {L : ℕ} (hL : 1 ≤ L) {β βc : ℝ≥0} (hc : criticalIntensity L = βc)
    (h0 : 0 < β) (h : β < βc) :
    susceptibility L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
      0 < Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal) := by
  have hs : Subcritical L β := by rw [Subcritical, hc]; exact ENNReal.coe_lt_coe.2 h
  refine ⟨susceptibility_lt_top hs, spatialSecondMoment_lt_top hs, ?_⟩
  have h1 := len_pos hL (Switching.flowTime_pos hL h0 hs)
  rwa [len, intAt_flowTime hL hs, ← Main.corrLength_eq_sqrt] at h1

/-- For large `r` the quantity `hitTime L r` in `core` is the time at which the correlation length
is `r`, and `runS L r` is `ξ² / χ` at the corresponding intensity. -/
theorem hitTime_genuine : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ᶠ r : ℝ in atTop,
    0 < hitTime L r ∧ len L (hitTime L r) = r ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 0 < flowTime L β → corrLength L β = r →
      runS L r = corrLength L β ^ 2 / (susceptibility L β).toReal := by
  obtain ⟨L₀, h⟩ := eventually_atTop.1 Main.eventually_clock
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨βc, cG, cS, H⟩ := h L hL
  filter_upwards [H.hit_uniq] with r h2
  have h1 := hitTime_spec h2
  refine ⟨h1.1, h1.2, fun β hβ ht hr => ?_⟩
  have hi := intAt_flowTime H.hL hβ
  have h3 : hitTime L r = flowTime L β :=
    h2.unique h1 ⟨ht, by rw [len, hi]; exact hr⟩
  rw [runS, h3, hi, flowS, corrLength_sq, chiReal_coe]

end Z6.TwoPoint
end
