module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Main.Integrate
public import Z6.TwoPoint.Main.Crude

/-!
# The conclusions at a fixed range

Source: proof of `main:two-point`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-! ### Large radii -/

theorem finite_ball (R : ℝ) : {x : Pt | rad x ≤ R}.Finite := by
  refine (Set.finite_Icc (fun _ : Fin 6 => -⌈R⌉) (fun _ => ⌈R⌉)).subset fun x hx => ?_
  have h : ∀ i, |x i| ≤ ⌈R⌉ := by
    intro i
    have h1 : ((x i : ℤ) : ℝ) ^ 2 ≤ rad x ^ 2 := by
      rw [rad_sq]
      exact Finset.single_le_sum (f := fun i => ((x i : ℤ) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : |((x i : ℤ) : ℝ)| ≤ rad x := abs_le_of_sq_le_sq h1 (norm_nonneg _)
    have h3 : ((|x i| : ℤ) : ℝ) ≤ (⌈R⌉ : ℝ) := by
      push_cast
      exact (h2.trans hx).trans (Int.le_ceil R)
    exact_mod_cast h3
  exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩

theorem rad_cofinite : Tendsto rad cofinite atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have h : {x : Pt | ¬ R ≤ rad x}.Finite :=
    (finite_ball R).subset fun x hx => (not_le.1 hx).le
  exact h

theorem exists_radius {P : Pt → Prop} (h : ∀ᶠ x in comap rad atTop, P x) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ x : Pt, R ≤ rad x → P x := by
  rw [eventually_comap] at h
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  exact ⟨max R 2, le_max_right _ _, fun x hx => hR _ ((le_max_left _ _).trans hx) x rfl⟩

theorem of_radius {P : Pt → Prop} {R : ℝ} (h : ∀ x : Pt, R ≤ rad x → P x) :
    ∀ᶠ x in comap rad atTop, P x := by
  rw [eventually_comap]
  filter_upwards [eventually_ge_atTop R] with r hr x hx
  exact h x (hx ▸ hr)

variable {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ}

theorem profileF_zero_pos : 0 < profileF 0 := heatInverse.2.2.1 0

/-! ### Relative and critical forms -/

theorem Clock.profile_crit (H : Clock L βc cG cS) (r : ℝ) : radialProfile L βc r = profileF 0 := by
  rw [radialProfile, ite_eq_right H.pos.ne', scaledRadius, H.crit]
  simp

/-- Source: `main:two-point`, the relative form. -/
theorem relative_of_additive (h : AdditiveForm L βc) : RelativeForm L βc := by
  intro B ε hB hε
  have hF := heatInverse.2.2.1 B
  obtain ⟨R, hR, h1⟩ := h (ε * profileF B) (by positivity)
  refine ⟨R, hR, fun x hx β hβ hβc hr => ?_⟩
  have h2 := h1 x hx β hβc
  have h3 : profileF B ≤ radialProfile L β (rad x) := by
    rw [radialProfile, ite_eq_right hβ.ne']
    refine profileF_anti ?_ hr
    unfold scaledRadius
    split_ifs
    · exact le_rfl
    · exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have h4 : 0 < radialProfile L β (rad x) := hF.trans_le h3
  rw [div_sub_one h4.ne', abs_div, abs_of_pos h4, div_lt_iff₀ h4]
  exact h2.trans_le (by gcongr)

theorem Clock.crit_lim (H : Clock L βc cG cS) (h : AdditiveForm L βc) :
    Tendsto (rescaledTau L βc) (comap rad atTop) (𝓝 (profileF 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, -, h1⟩ := h ε hε
  refine of_radius (R := R) fun x hx => ?_
  have h2 := h1 x hx βc le_rfl
  rwa [H.profile_crit] at h2

/-- The critical ratio tends to one, for any amplitude. Source: `main:two-point`. -/
theorem Clock.crit_ratio (H : Clock L βc cG cS) (h : AdditiveForm L βc) {c : ℝ}
    (hc : SAmplitude L βc c) :
    Tendsto (fun x : Pt => tau L βc x / ((3 * (2 : ℝ) ^ (1/21 : ℝ) / (Real.pi^3 * c)) *
      (Real.log (rad x)) ^ (1/21 : ℝ) / rad x ^ 4)) (comap rad atTop) (𝓝 1) := by
  have hc0 := hc.1
  have hk : Tendsto (fun x : Pt => amplitudeFactor L (rad x)) (comap rad atTop) (𝓝 c) :=
    (H.runS_lim c hc).comp tendsto_comap
  have h1 := ((H.crit_lim h).div_const (profileF 0)).mul
    ((tendsto_const_nhds (x := c)).div hk hc0.ne')
  rw [div_self profileF_zero_pos.ne', div_self hc0.ne', mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [of_radius (R := 2) (P := fun x => 2 ≤ rad x) fun _ h => h,
    hk.eventually (lt_mem_nhds hc0)] with x hx hκ
  have hx0 : 0 < rad x := by linarith
  have hl : 0 < Real.log (rad x) := Real.log_pos (by linarith)
  have hp := Real.pi_pos
  have e1 : (2 * Real.log (rad x)) ^ (1/21 : ℝ) =
      (2 : ℝ) ^ (1/21 : ℝ) * Real.log (rad x) ^ (1/21 : ℝ) :=
    Real.mul_rpow (by norm_num) hl.le
  have hS : runS L (rad x) ≠ 0 := by
    intro h0
    rw [amplitudeFactor, h0, zero_mul] at hκ
    exact lt_irrefl _ hκ
  have h2 : (2 : ℝ) ^ (1/21 : ℝ) ≠ 0 := by positivity
  have h3 : Real.log (rad x) ^ (1/21 : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [heatInverse.1, rescaledTau, amplitudeFactor, e1]
  field_simp

theorem Clock.critical (H : Clock L βc cG cS) (h : AdditiveForm L βc) {c : ℝ}
    (hc : SAmplitude L βc c) : CriticalForm L βc c := fun ε hε =>
  exists_radius ((Metric.tendsto_nhds.1 (H.crit_ratio h hc)) ε hε)

/-! ### Bounds -/

theorem decayFactor_anti {β : ℝ≥0} {c c' r : ℝ} (hr : 0 ≤ r) (h : c' ≤ c) :
    decayFactor L β c r ≤ decayFactor L β c' r := by
  unfold decayFactor
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · have h1 : 0 ≤ (corrLength L β)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)

theorem decayFactor_nonneg {β : ℝ≥0} {c r : ℝ} : 0 ≤ decayFactor L β c r := by
  unfold decayFactor
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · have h1 : 0 ≤ (corrLength L β)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    positivity

theorem exp_le_decayFactor {β : ℝ≥0} (h0 : β ≠ 0) (hs : Subcritical L β) {c r : ℝ} (hc : 0 ≤ c)
    (hr : 0 ≤ r) : Real.exp (-c * (r / corrLength L β)) ≤ decayFactor L β c r := by
  rw [decayFactor, ite_eq_right h0, ite_eq_right hs.ne]
  have h1 : 0 ≤ (corrLength L β)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h2 : 0 < 1 + (corrLength L β)⁻¹ := by linarith
  have h3 := Real.log_le_sub_one_of_pos h2
  rw [Real.rpow_def_of_pos h2, Real.exp_le_exp, div_eq_mul_inv]
  have h4 : 0 ≤ c * r := by positivity
  nlinarith

/-- Source: `main:two-point`, the last display. -/
theorem Clock.bounds (H : Clock L βc cG cS) {C c η t₁ r₁ : ℝ} (hU : UpBound L βc C c η t₁ r₁)
    (h : AdditiveForm L βc) (hpos : ∀ x : Pt, 0 < tau L βc x) : UniformBounds L βc := by
  have ht₁ : 0 < t₁ := by linarith [hU.ht₁]
  have hC := hU.hC
  have hc := hU.hc
  -- the lower bound
  have low : ∃ K : ℝ, 0 < K ∧ ∀ x : Pt, 2 ≤ rad x → gaugeU (rad x) ≤ K * tau L βc x := by
    have hk : Tendsto (fun x : Pt => amplitudeFactor L (rad x)) (comap rad atTop) (𝓝 cS) :=
      H.amplitudeFactor_lim.comp tendsto_comap
    have h1 := (H.crit_lim h).div hk H.cS_pos.ne'
    have hq : 0 < profileF 0 / cS := div_pos profileF_zero_pos H.cS_pos
    obtain ⟨R, -, hR⟩ := exists_radius ((h1.eventually (lt_mem_nhds (half_lt_self hq))).and
      (hk.eventually (lt_mem_nhds H.cS_pos)))
    set S := (finite_ball R).toFinset with hS
    have hU0 : ∀ x ∈ S, 0 ≤ |gaugeU (rad x)| / tau L βc x := fun x _ =>
      div_nonneg (abs_nonneg _) (hpos x).le
    refine ⟨2 / (profileF 0 / cS) + ∑ x ∈ S, |gaugeU (rad x)| / tau L βc x,
      add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg hU0), fun x hx => ?_⟩
    have ht := hpos x
    have hUp := gaugeU_pos hx
    rcases le_total R (rad x) with hr | hr
    · obtain ⟨h2, h3⟩ := hR x hr
      simp only [Pi.div_apply] at h2
      rw [rescaledTau_eq L βc hx, mul_div_cancel_left₀ _ h3.ne', lt_div_iff₀ hUp] at h2
      have h4 : gaugeU (rad x) ≤ 2 / (profileF 0 / cS) * tau L βc x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hq]
        linarith
      have h5 : 0 ≤ (∑ x ∈ S, |gaugeU (rad x)| / tau L βc x) * tau L βc x :=
        mul_nonneg (Finset.sum_nonneg hU0) ht.le
      linarith [add_mul (2 / (profileF 0 / cS)) (∑ x ∈ S, |gaugeU (rad x)| / tau L βc x)
        (tau L βc x)]
    · have hx : x ∈ S := (finite_ball R).mem_toFinset.2 hr
      have h2 := Finset.single_le_sum hU0 hx
      have h3 : gaugeU (rad x) = |gaugeU (rad x)| / tau L βc x * tau L βc x := by
        rw [div_mul_cancel₀ _ ht.ne', abs_of_pos hUp]
      calc gaugeU (rad x) = |gaugeU (rad x)| / tau L βc x * tau L βc x := h3
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (h2.trans ?_) ht.le
          exact le_add_of_nonneg_left (by positivity)
  obtain ⟨K, hK, hlow⟩ := low
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ :=
    (smallBeta L H.hL (intAt L t₁) (H.int_pos ht₁) (H.sub_int t₁ ht₁.le)).1
  set c' := min K⁻¹ (min c c₂) with hc'
  have hc'1 : c' ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c', max C C₂, by positivity, by positivity, fun x hx => ⟨?_, fun β hβ => ?_⟩⟩
  · have hUp := gaugeU_pos hx
    calc c' * gaugeU (rad x) ≤ K⁻¹ * gaugeU (rad x) := by gcongr; exact min_le_left _ _
      _ ≤ K⁻¹ * (K * tau L βc x) := by gcongr; exact hlow x hx
      _ = _ := by field_simp
  · have hUp := gaugeU_pos hx
    have hr : 0 ≤ rad x := by linarith
    rcases le_or_gt β (intAt L t₁) with h3 | h3
    · refine (h2 x hx β h3).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hUp.le)
        (decayFactor_anti hr hc'2) decayFactor_nonneg (by positivity)
    have hβ0 : β ≠ 0 := (lt_of_le_of_lt zero_le h3).ne'
    rcases eq_or_lt_of_le hβ with h4 | h4
    · have hd : decayFactor L β c' (rad x) = 1 := by
        rw [decayFactor, ite_eq_right hβ0, h4, H.crit]
        simp
      rw [hd, mul_one, h4]
      have h5 : Tendsto (fun t : ℝ => tau L (intAt L t) x) atTop (𝓝 (tau L βc x)) :=
        ((modelLimits L H.hL).2.1 x βc H.pos).comp H.int_lim
      refine le_of_tendsto h5 ?_
      filter_upwards [eventually_ge_atTop t₁] with t ht
      have h6 := hU.bound t ht x hx
      have hl := H.len_pos (ht₁.trans_le ht)
      have h7 : Real.exp (-c * (rad x / len L t)) ≤ 1 := by
        have : 0 ≤ rad x / len L t := by positivity
        exact Real.exp_le_one_iff.2 (by nlinarith)
      rw [relTau, div_le_iff₀ hUp] at h6
      refine h6.trans (mul_le_mul_of_nonneg_right ?_ hUp.le)
      exact (mul_le_of_le_one_right hC.le h7).trans (le_max_left _ _)
    · have hs : Subcritical L β := by rw [Subcritical, H.crit]; exact ENNReal.coe_lt_coe.2 h4
      obtain ⟨-, hti⟩ := H.int_time β hs
      have ht : t₁ ≤ flowTime L β := by
        have := flowTime_lt H.hL hs h3
        rw [H.time_int t₁ ht₁.le] at this
        exact this.le
      have h6 := hU.bound _ ht x hx
      rw [relTau, len, hti, div_le_iff₀ hUp] at h6
      have h7 := (exp_le_decayFactor hβ0 hs hc.le hr).trans (decayFactor_anti hr hc'1)
      calc tau L β x ≤ C * Real.exp (-c * (rad x / corrLength L β)) * gaugeU (rad x) := h6
        _ ≤ max C C₂ * decayFactor L β c' (rad x) * gaugeU (rad x) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) h7
            (Real.exp_pos _).le (by positivity)) hUp.le
        _ = _ := by ring

/-! ### The form with explicit powers of the logarithm -/

/-- The uniform profile with the amplitude in place of `S` at the clock value of the radius. -/
theorem Clock.explicit (H : Clock L βc cG cS) (h : AdditiveForm L βc) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ x : Pt, R ≤ rad x → ∀ β : ℝ≥0, β ≤ βc →
      |cS * rad x ^ 4 / (2 * Real.log (rad x)) ^ (1 / 21 : ℝ) * tau L β x -
        radialProfile L β (rad x)| < ε := by
  intro ε hε
  have hF := profileF_zero_pos
  have hk : Tendsto (fun x : Pt => amplitudeFactor L (rad x)) (comap rad atTop) (𝓝 cS) :=
    H.amplitudeFactor_lim.comp tendsto_comap
  have h1 := ((tendsto_const_nhds (x := cS)).div hk H.cS_pos.ne').sub_const 1
  rw [div_self H.cS_pos.ne', sub_self] at h1
  have h2 := h1.abs.mul_const (profileF 0 + 1)
  rw [abs_zero, zero_mul] at h2
  obtain ⟨R₁, hR₁, h3⟩ := h (min (ε / 2) 1) (by positivity)
  obtain ⟨R₂, hR₂, h4⟩ := exists_radius ((h2.eventually (gt_mem_nhds
    (by positivity : 0 < ε / 2))).and (hk.eventually (lt_mem_nhds H.cS_pos)))
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), fun x hx β hβ => ?_⟩
  have h5 := h3 x ((le_max_left _ _).trans hx) β hβ
  obtain ⟨h6, h7⟩ := h4 x ((le_max_right _ _).trans hx)
  simp only [Pi.div_apply] at h6
  have hx2 : 2 ≤ rad x := hR₁.trans ((le_max_left _ _).trans hx)
  have hx0 : 0 < rad x := by linarith
  have h8 := one_le_two_log hx2
  have h9 : (2 * Real.log (rad x)) ^ (1 / 21 : ℝ) ≠ 0 := by positivity
  have e1 : cS * rad x ^ 4 / (2 * Real.log (rad x)) ^ (1 / 21 : ℝ) * tau L β x =
      cS / amplitudeFactor L (rad x) * rescaledTau L β x := by
    rw [rescaledTau_eq L β hx2, gaugeU]
    have := h7.ne'
    field_simp
  have hp : 0 ≤ radialProfile L β (rad x) ∧ radialProfile L β (rad x) ≤ profileF 0 := by
    unfold radialProfile
    split_ifs
    · exact ⟨le_rfl, hF.le⟩
    · refine ⟨profileF_nonneg _, profileF_anti le_rfl ?_⟩
      unfold scaledRadius
      split_ifs
      · exact le_rfl
      · exact div_nonneg hx0.le (Real.sqrt_nonneg _)
  have h10 : |rescaledTau L β x| ≤ profileF 0 + 1 := by
    have := abs_lt.1 (h5.trans_le (min_le_right _ _))
    exact abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have e2 : cS / amplitudeFactor L (rad x) * rescaledTau L β x - radialProfile L β (rad x) =
      (cS / amplitudeFactor L (rad x) - 1) * rescaledTau L β x +
        (rescaledTau L β x - radialProfile L β (rad x)) := by ring
  rw [e1, e2]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul]
  have h11 : |cS / amplitudeFactor L (rad x) - 1| * |rescaledTau L β x| ≤
      |cS / amplitudeFactor L (rad x) - 1| * (profileF 0 + 1) := by gcongr
  linarith [h5.trans_le (min_le_left _ _)]

end Z6.TwoPoint.Main
end
