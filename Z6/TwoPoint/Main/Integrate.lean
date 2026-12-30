module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Main.Window
public import Z6.TwoPoint.Main.Profile

/-!
# Integration and the endpoints

Source: `tp:integrate`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-- The factor between `relTau` and `rescaledTau`. -/
def amplitudeFactor (L : ℕ) (r : ℝ) : ℝ := runS L r * (2 * Real.log r) ^ (1 / 21 : ℝ)

theorem rescaledTau_eq (L : ℕ) (β : ℝ≥0) {x : Pt} (hx : 2 ≤ rad x) :
    rescaledTau L β x = amplitudeFactor L (rad x) * (tau L β x / gaugeU (rad x)) := by
  have h1 := one_le_two_log hx
  have h2 : 0 < rad x := by linarith
  have h3 : (2 * Real.log (rad x)) ^ (1 / 21 : ℝ) ≠ 0 := by positivity
  rw [rescaledTau, amplitudeFactor, gaugeU]
  field_simp

variable {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ}

theorem Clock.amplitudeFactor_lim (H : Clock L βc cG cS) :
    Tendsto (amplitudeFactor L) atTop    (𝓝 cS) :=
  H.runS_lim cS H.amp

theorem Clock.amplitudeFactor_bounds (H : Clock L βc cG cS) :
    ∀ᶠ r : ℝ in atTop, 0 < amplitudeFactor L r ∧ amplitudeFactor L r ≤ cS + 1 := by
  filter_upwards [H.amplitudeFactor_lim.eventually (lt_mem_nhds H.cS_pos),
    H.amplitudeFactor_lim.eventually (gt_mem_nhds (by linarith : cS < cS + 1))] with r h1 h2
  exact ⟨h1, h2.le⟩

theorem UpBound.supRel_le {C c η t₁ r₁ : ℝ} (hU : UpBound L βc C c η t₁ r₁)
    (H : Clock L βc cG cS) {t : ℝ} (ht : t₁ ≤ t) : supRel L t ≤ 1 + C := by
  refine Main.supRel_le_of_forall hU.hC.le fun x hx => (hU.bound t ht x hx).trans ?_
  have hl := H.len_pos (by linarith [hU.ht₁] : 0 < t)
  have hc := hU.hc
  have : 0 ≤ rad x / len L t := by positivity
  exact mul_le_of_le_one_right hU.hC.le (Real.exp_le_one_iff.2 (by nlinarith))

/-- The two radii of the annulus containing all ratios in the window. -/
theorem Clock.annulus (H : Clock L βc cG cS) (D : ℝ) :
    ∀ᶠ p in window D,
      Real.exp (-p.2 / 2) ∈ Icc (Real.exp (-D / 2) / 2) (2 * Real.exp (D / 2)) ∧
      p.1 / len L (hitTime L p.1 + p.2) ∈ Icc (Real.exp (-D / 2) / 2) (2 * Real.exp (D / 2)) := by
  have hp1 := Real.exp_pos (-D / 2)
  have hp2 := Real.exp_pos (D / 2)
  filter_upwards [window_shift D,
    (Metric.tendsto_nhds.1 (H.ratio_lim D)) (min (Real.exp (-D / 2) / 2) (Real.exp (D / 2)))
      (by positivity)] with p hu hd
  have h1 : Real.exp (-D / 2) ≤ Real.exp (-p.2 / 2) := Real.exp_le_exp.2 (by linarith [hu.2])
  have h2 : Real.exp (-p.2 / 2) ≤ Real.exp (D / 2) := Real.exp_le_exp.2 (by linarith [hu.1])
  rw [Real.dist_eq, sub_zero, lt_min_iff] at hd
  have h3 := abs_lt.1 hd.1
  have h4 := abs_lt.1 hd.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [h3.1], by linarith [h4.2]⟩⟩

/-- The main term in the window. Source: `tp:integrate`, step 1. -/
theorem Clock.main_window (H : Clock L βc cG cS) {α : ℝ} (hα : 0 < α) (D : ℝ) :
    Tendsto (fun p : ℝ × ℝ => amplitudeFactor L p.1 * (unitFactor L (hitTime L p.1 + p.2) p.1 *
        smoothKernelH ((hitTime L p.1 + p.2) ^ (-α)) (p.1 / len L (hitTime L p.1 + p.2))) -
      Real.exp (-p.2 / 2) ^ 4 * TwoPoint.kernelH (Real.exp (-p.2 / 2))) (window D) (𝓝 0) := by
  set a := Real.exp (-D / 2) / 2 with ha
  set b := 2 * Real.exp (D / 2) with hb
  have ha0 : 0 < a := by positivity
  have hann := H.annulus D
  have hv : ∀ᶠ p in window D, Real.exp (-p.2 / 2) ∈ Icc a b := hann.mono fun p h => h.1
  have hρ : ∀ᶠ p in window D, p.1 / len L (hitTime L p.1 + p.2) ∈ Icc a b :=
    hann.mono fun p h => h.2
  have hHc : ContinuousOn TwoPoint.kernelH (Icc a b) :=
    heatInverse.2.2.2.2.2.2.1.mono fun x hx => ha0.trans_le hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hHc
  have hlim := H.ratio_lim D
  have h4 := tendsto_comp_sub (f := fun x => x ^ 4) (a := a) (b := b)
    (continuous_pow 4).continuousOn hlim hρ hv
  have hS := (H.S_ratio D).sub_const 1
  rw [sub_self] at hS
  have hbd4 : ∀ᶠ p in window D, |Real.exp (-p.2 / 2) ^ 4| ≤ max 1 (max (b ^ 4) M) := by
    filter_upwards [hv] with p hp
    have := Real.exp_pos (-p.2 / 2)
    rw [abs_of_pos (by positivity)]
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have := hp.2
    gcongr
  have hX := tendsto_mul_sub (X' := fun _ => 1) hS h4
    (Eventually.of_forall fun p => by rw [abs_one]; exact le_max_left 1 (max (b ^ 4) M)) hbd4
  have hY1 := tendsto_comp_sub hHc hlim hρ hv
  have hd : Tendsto (fun p : ℝ × ℝ => (hitTime L p.1 + p.2) ^ (-α)) (window D) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_rpow_neg_atTop hα).comp (H.time_atTop D), ?_⟩
    filter_upwards [(H.time_atTop D).eventually_gt_atTop 0] with p hp
    exact Real.rpow_pos_of_pos hp _
  have hY2 : Tendsto (fun p : ℝ × ℝ =>
      smoothKernelH ((hitTime L p.1 + p.2) ^ (-α)) (p.1 / len L (hitTime L p.1 + p.2)) -
        TwoPoint.kernelH (p.1 / len L (hitTime L p.1 + p.2))) (window D) (𝓝 0) := by
    rcases lt_or_ge a b with hab | hab
    · have hun := heatInverse.2.2.2.2.2.2.2.1 a b ha0 hab
      rw [Metric.tendstoUniformlyOn_iff] at hun
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hd.eventually (hun ε hε), hρ] with p h1 h2
      have h3 := h1 _ h2
      rw [dist_comm] at h3
      simpa [Real.dist_eq] using h3
    · have hun := heatInverse.2.2.2.2.2.2.2.1 a (a + 1) ha0 (by linarith)
      rw [Metric.tendstoUniformlyOn_iff] at hun
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hd.eventually (hun ε hε), hρ] with p h1 h2
      have h3 := h1 _ ⟨h2.1, by linarith [h2.2]⟩
      rw [dist_comm] at h3
      simpa [Real.dist_eq] using h3
  have hY : Tendsto (fun p : ℝ × ℝ =>
      smoothKernelH ((hitTime L p.1 + p.2) ^ (-α)) (p.1 / len L (hitTime L p.1 + p.2)) -
        TwoPoint.kernelH (Real.exp (-p.2 / 2))) (window D) (𝓝 0) := by
    have := hY2.add hY1
    rw [add_zero] at this
    refine this.congr fun p => ?_
    ring
  have hbdH : ∀ᶠ p in window D,
      |TwoPoint.kernelH (Real.exp (-p.2 / 2))| ≤ max 1 (max (b ^ 4) M) := by
    filter_upwards [hv] with p hp
    exact (hM _ hp).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hbdX : ∀ᶠ p in window D, |1 * Real.exp (-p.2 / 2) ^ 4| ≤ max 1 (max (b ^ 4) M) := by
    simpa only [one_mul] using hbd4
  have key := tendsto_mul_sub hX hY hbdX hbdH
  refine key.congr' ?_
  filter_upwards [(window_fst D).eventually_ge_atTop 2,
    (H.time_atTop D).eventually_gt_atTop 0] with p hr ht
  have h1 := one_le_two_log hr
  have h2 : (2 * Real.log p.1) ^ (1 / 21 : ℝ) ≠ 0 := by positivity
  have h3 := (H.S_pos ht).ne'
  rw [H.unitFactor_eq ht hr, amplitudeFactor, one_mul]
  field_simp

/-- The rescaled derivative in the window. Source: `tp:integrate`, step 1. -/
theorem Clock.deriv_window (H : Clock L βc cG cS) {α C c η t₁ r₁ C' c' η' t₁' r₁' : ℝ}
    (hα : 0 < α) (hD : DiffBound L α C c η t₁ r₁) (hU : UpBound L βc C' c' η' t₁' r₁')
    (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in window D, ∀ x : Pt, rad x = p.1 →
      |amplitudeFactor L p.1 * deriv (relTau L x) (hitTime L p.1 + p.2) -
        Real.exp (-p.2 / 2) ^ 4 * TwoPoint.kernelH (Real.exp (-p.2 / 2))| ≤ ε := by
  have hC := hD.hC
  have hC' := hU.hC
  have hcS := H.cS_pos
  set b := 2 * Real.exp (D / 2) with hb
  have herr : Tendsto (fun p : ℝ × ℝ => (cS + 1) * (C * (1 + C') * b ^ η) *
      (hitTime L p.1 + p.2) ^ (-η)) (window D) (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hD.hη).comp (H.time_atTop D)).const_mul
      ((cS + 1) * (C * (1 + C') * b ^ η))
  filter_upwards [(Metric.tendsto_nhds.1 (H.main_window hα D)) (ε / 2) (by positivity),
    herr.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)),
    H.annulus D, (window_fst D).eventually H.amplitudeFactor_bounds,
    (window_fst D).eventually_ge_atTop r₁,
    (H.time_atTop D).eventually_ge_atTop (max t₁ t₁')] with p h1 h2 h3 h4 h5 h6 x hx
  have ht1 : t₁ ≤ hitTime L p.1 + p.2 := (le_max_left _ _).trans h6
  have ht2 : t₁' ≤ hitTime L p.1 + p.2 := (le_max_right _ _).trans h6
  have h7 := (hD.bound _ ht1 _ ⟨ht1, le_rfl⟩ x (by rw [hx]; exact h5)).2.2
  rw [hx] at h7
  rw [Real.dist_eq, sub_zero] at h1
  set t := hitTime L p.1 + p.2 with ht
  set ρ := p.1 / len L t with hρ
  set main := unitFactor L t p.1 * smoothKernelH (t ^ (-α)) ρ with hmain
  have ht0 : 0 < t := by linarith [hD.ht₁]
  have hρ0 : 0 < ρ := (by positivity : 0 < Real.exp (-D / 2) / 2).trans_le h3.2.1
  have henv : envelope η c ρ ≤ b ^ η := by
    have e1 : Real.exp (-c * ρ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hD.hc])
    have e2 : ρ ^ η ≤ b ^ η := Real.rpow_le_rpow hρ0.le h3.2.2 hD.hη.le
    calc envelope η c ρ ≤ b ^ η * 1 := by unfold envelope; gcongr
      _ = _ := mul_one _
  have henv0 : 0 ≤ envelope η c ρ := by unfold envelope; positivity
  have hcap := hU.supRel_le H ht2
  have hcap1 := one_le_supRel L t
  have h8 : |amplitudeFactor L p.1 * (deriv (relTau L x) t - main)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos h4.1]
    refine le_trans ?_ h2.le
    calc amplitudeFactor L p.1 * |deriv (relTau L x) t - main|
        ≤ (cS + 1) * (C * supRel L t * t ^ (-η) * envelope η c ρ) := by
          have := h4.2; gcongr
      _ ≤ (cS + 1) * (C * (1 + C') * t ^ (-η) * b ^ η) := by gcongr
      _ = _ := by ring
  have h9 : amplitudeFactor L p.1 * deriv (relTau L x) t -
      Real.exp (-p.2 / 2) ^ 4 * TwoPoint.kernelH (Real.exp (-p.2 / 2)) =
      amplitudeFactor L p.1 * (deriv (relTau L x) t - main) + (amplitudeFactor L p.1 * main -
        Real.exp (-p.2 / 2) ^ 4 * TwoPoint.kernelH (Real.exp (-p.2 / 2))) := by ring
  rw [h9]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- Integration over the window. Source: `tp:integrate`, step 1. -/
theorem Clock.middle (H : Clock L βc cG cS) {α C c η t₁ r₁ C' c' η' t₁' r₁' : ℝ}
    (hα : 0 < α) (hD : DiffBound L α C c η t₁ r₁) (hU : UpBound L βc C' c' η' t₁' r₁')
    {D ε : ℝ} (hD0 : 0 < D) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ x : Pt, rad x = r → ∀ u ∈ Icc (-D) D,
      |(amplitudeFactor L r * relTau L x (hitTime L r + u) - profileF (Real.exp (-u / 2))) -
        (amplitudeFactor L r * relTau L x (hitTime L r - D) -
          profileF (Real.exp (D / 2)))| ≤ ε := by
  have h1 := eventually_window.1 ((H.deriv_window hα hD hU D
    (by positivity : 0 < ε / (2 * D))).and ((H.time_atTop D).eventually_gt_atTop 0))
  filter_upwards [h1] with r hr x hx u hu
  have hderiv : ∀ s ∈ Icc (-D) D, HasDerivWithinAt
      (fun s => amplitudeFactor L r * relTau L x (hitTime L r + s) - profileF (Real.exp (-s / 2)))
      (amplitudeFactor L r * deriv (relTau L x) (hitTime L r + s) -
        Real.exp (-s / 2) ^ 4 * TwoPoint.kernelH (Real.exp (-s / 2))) (Icc (-D) D) s := by
    intro s hs
    have ht := (hr s hs).2
    have h2 : HasDerivAt (relTau L x) (deriv (relTau L x) (hitTime L r + s)) (hitTime L r + s) :=
      (H.hasDeriv_relTau ht x).differentiableAt.hasDerivAt
    have h3 := h2.comp_const_add (hitTime L r) s
    exact ((h3.const_mul (amplitudeFactor L r)).sub (hasDerivAt_profileF_exp s)).hasDerivWithinAt
  have h4 := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun s hs => (hr s hs).1 x hx) (left_mem_Icc.2 (by linarith)) hu
  have h5 : ε / (2 * D) * ‖u - -D‖ ≤ ε := by
    have h6 : ‖u - -D‖ ≤ 2 * D := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hu.1, hu.2]
    calc _ ≤ ε / (2 * D) * (2 * D) := by gcongr
      _ = ε := by field_simp
  have h7 := h4.trans h5
  simp only [Real.norm_eq_abs, neg_neg] at h7
  rw [sub_eq_add_neg (hitTime L r) D]
  exact h7

/-- A late shift making all boundary terms small. -/
theorem choose_shift {ε A C c η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ A * (C * Real.exp (-c * (Real.exp (D / 2) / 2))) < ε ∧
      profileF (Real.exp (D / 2) / 2) < ε ∧ A * (C * (2 * Real.exp (-D / 2)) ^ η) < ε ∧
      profileF 0 - profileF (2 * Real.exp (-D / 2)) < ε := by
  have h1 : Tendsto (fun D : ℝ => Real.exp (D / 2) / 2) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_div_const two_pos
  have h2 : Tendsto (fun D : ℝ => 2 * Real.exp (-D / 2)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun D : ℝ => Real.exp (-(D / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
    have h4 := h3.const_mul 2
    rw [mul_zero] at h4
    refine h4.congr fun D => ?_
    ring_nf
  have a1 : Tendsto (fun D : ℝ => A * (C * Real.exp (-c * (Real.exp (D / 2) / 2)))) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun z : ℝ => Real.exp (-c * z)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      refine this.congr fun z => ?_
      simp
    simpa using ((h3.comp h1).const_mul C).const_mul A
  have a2 := heatInverse.2.2.2.2.1.comp h1
  have a3 : Tendsto (fun D : ℝ => A * (C * (2 * Real.exp (-D / 2)) ^ η)) atTop (𝓝 0) := by
    have h3 := h2.rpow_const (p := η) (Or.inr hη.le)
    rw [Real.zero_rpow hη.ne'] at h3
    simpa using (h3.const_mul C).const_mul A
  have a4 : Tendsto (fun D : ℝ => profileF 0 - profileF (2 * Real.exp (-D / 2))) atTop (𝓝 0) := by
    have h3 := ((heatInverse.2.1.tendsto 0).comp h2).const_sub (profileF 0)
    rw [sub_self] at h3
    exact h3
  obtain ⟨D, h3, h4, h5, h6, h7⟩ := ((eventually_gt_atTop 0).and
    ((a1.eventually (gt_mem_nhds hε)).and ((a2.eventually (gt_mem_nhds hε)).and
      ((a3.eventually (gt_mem_nhds hε)).and (a4.eventually (gt_mem_nhds hε)))))).exists
  exact ⟨D, h3, h4, h5, h6, h7⟩

/-- At zero intensity there is no connection to another site (from the bound for small
intensities). -/
theorem tau_zero (hL : 1 ≤ L) (hp : 0 < βc) (hc : criticalIntensity L = βc) {x : Pt}
    (hx : 2 ≤ rad x) : tau L 0 x = 0 := by
  have hs : Subcritical L (βc / 2) := by
    rw [Subcritical, hc]
    exact ENNReal.coe_lt_coe.2 (NNReal.half_lt_self hp.ne')
  obtain ⟨c, C, -, -, h⟩ := (smallBeta L hL (βc / 2) (by positivity) hs).1
  have h1 := h x hx 0 (by positivity)
  simp only [decayFactor, ite_true, mul_zero] at h1
  exact le_antisymm h1 ENNReal.toReal_nonneg

/-- What the integration gives at one radius `r`, with time shift `D` and error `ε`. -/
structure Ends (L : ℕ) (βc : ℝ≥0) (ε D : ℝ) (x : Pt) : Prop where
  early_pos : 0 < hitTime L (rad x) + -D
  late_pos : 0 < hitTime L (rad x) + D
  early : amplitudeFactor L (rad x) * relTau L x (hitTime L (rad x) + -D) ≤ ε
  earlyF : profileF (rad x / len L (hitTime L (rad x) + -D)) ≤ ε
  mid : ∀ u ∈ Icc (-D) D, |amplitudeFactor L (rad x) * relTau L x (hitTime L (rad x) + u) -
    profileF (rad x / len L (hitTime L (rad x) + u))| ≤ 4 * ε
  late : amplitudeFactor L (rad x) *
    (tau L βc x / gaugeU (rad x) - relTau L x (hitTime L (rad x) + D)) ≤ ε
  lateF : profileF 0 - profileF (rad x / len L (hitTime L (rad x) + D)) ≤ ε
  rec_early : ∀ t ∈ Ioc 0 (hitTime L (rad x) + -D), len L t ≤ len L (hitTime L (rad x) + -D)
  rec_late : ∀ t ≥ hitTime L (rad x) + D, len L (hitTime L (rad x) + D) ≤ len L t

/-- Source: `tp:integrate`, step 2: the two ends of the window. -/
theorem Clock.ends (H : Clock L βc cG cS) {α C c η t₁ r₁ C' c' η' t₁' r₁' : ℝ}
    (hα : 0 < α) (hD : DiffBound L α C c η t₁ r₁) (hU : UpBound L βc C' c' η' t₁' r₁')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℝ in atTop, ∀ x : Pt, rad x = r → Ends L βc ε D x := by
  have hcS := H.cS_pos
  have hC' := hU.hC
  have hc' := hU.hc
  obtain ⟨D, hD0, b1, b2, b3, b4⟩ :=
    choose_shift (A := cS + 1) (C := C') hε hU.hc hU.hη
  have hp1 := Real.exp_pos (D / 2)
  have hp2 := Real.exp_pos (-D / 2)
  have hF := eventually_window.1 (Metric.tendsto_nhds.1 (tendsto_comp_sub
      (f := profileF) (a := Real.exp (-D / 2) / 2) (b := 2 * Real.exp (D / 2))
      heatInverse.2.1.continuousOn (H.ratio_lim D)
      ((H.annulus D).mono fun p h => h.2) ((H.annulus D).mono fun p h => h.1)) ε hε)
  have hlow := H.ratio_at (-D)
  rw [neg_neg] at hlow
  refine ⟨D, hD0, ?_⟩
  filter_upwards [H.middle hα hD hU hD0 hε, hF, H.amplitudeFactor_bounds,
    hlow.eventually (lt_mem_nhds (by linarith : Real.exp (D / 2) / 2 < Real.exp (D / 2))),
    (H.ratio_at D).eventually (gt_mem_nhds
      (by linarith : Real.exp (-D / 2) < 2 * Real.exp (-D / 2))),
    H.hitTime_atTop.eventually_ge_atTop (max t₁' 1 + D),
    (tendsto_atTop_add_const_right _ (-D) H.hitTime_atTop).eventually H.len_record,
    (tendsto_atTop_add_const_right _ D H.hitTime_atTop).eventually
      (eventually_forall_ge_atTop.2 H.len_record),
    eventually_ge_atTop (max 2 r₁')] with r hmid hF hk hl hh hT hrec hrec' hr2 x hx
  subst hx
  have hx2 : 2 ≤ rad x := (le_max_left _ _).trans hr2
  have hxr : r₁' ≤ rad x := (le_max_right _ _).trans hr2
  have hT1 := le_max_left t₁' 1
  have hT2 := le_max_right t₁' 1
  have hs0 : 0 < hitTime L (rad x) + -D := by linarith
  have he0 : 0 < hitTime L (rad x) + D := by linarith
  have hlD := H.len_pos he0
  have early : amplitudeFactor L (rad x) * relTau L x (hitTime L (rad x) + -D) ≤ ε := by
    have h1 := hU.bound (hitTime L (rad x) + -D) (by linarith) x hx2
    have h2 : Real.exp (-c' * (rad x / len L (hitTime L (rad x) + -D))) ≤
        Real.exp (-c' * (Real.exp (D / 2) / 2)) := Real.exp_le_exp.2 (by nlinarith)
    refine le_trans ?_ b1.le
    exact mul_le_mul hk.2 (h1.trans (mul_le_mul_of_nonneg_left h2 hC'.le))
      (relTau_nonneg L hx2 _) (by linarith)
  refine ⟨hs0, he0, early, (profileF_anti (by positivity) hl.le).trans b2.le, ?_, ?_, ?_, hrec,
    fun t ht => hrec' t ht _ ⟨he0, ht⟩⟩
  · intro u hu
    have midF : profileF (Real.exp (D / 2)) ≤ ε :=
      (profileF_anti (by positivity) (by linarith)).trans b2.le
    have h1 := abs_le.1 (hmid x rfl u hu)
    have h2 := hF u hu
    rw [Real.dist_eq, sub_zero] at h2
    have h3 := abs_lt.1 h2
    have h4 : 0 ≤ amplitudeFactor L (rad x) * relTau L x (hitTime L (rad x) - D) :=
      mul_nonneg hk.1.le (relTau_nonneg L hx2 _)
    have h5 := profileF_nonneg (Real.exp (D / 2))
    rw [← sub_eq_add_neg] at early
    exact abs_le.2 ⟨by linarith [h1.1, h3.2], by linarith [h1.2, h3.1]⟩
  · have h6 := hU.crit (hitTime L (rad x) + D) (by linarith) x hxr
    refine le_trans ?_ b3.le
    refine mul_le_mul hk.2 (h6.2.trans (mul_le_mul_of_nonneg_left ?_ hC'.le)) h6.1 (by linarith)
    exact Real.rpow_le_rpow (by positivity) hh.le hU.hη.le
  · have h9 : profileF (2 * Real.exp (-D / 2)) ≤ profileF (rad x / len L (hitTime L (rad x) + D)) :=
      profileF_anti (by positivity) hh.le
    linarith

/-- Values between the late end and criticality. -/
theorem Ends.after {ε D : ℝ} {x : Pt} (E : Ends L βc ε D x) (hD : 0 < D)
    (hκ : 0 < amplitudeFactor L (rad x)) {y q : ℝ} (h1 : relTau L x (hitTime L (rad x) + D) ≤ y)
    (h2 : y ≤ tau L βc x / gaugeU (rad x))
      (h3 : profileF (rad x / len L (hitTime L (rad x) + D)) ≤ q)
    (h4 : q ≤ profileF 0) : |amplitudeFactor L (rad x) * y - q| ≤ 6 * ε := by
  have h5 := abs_le.1 (E.mid D ⟨by linarith, le_rfl⟩)
  have h6 := E.late
  have h7 := mul_le_mul_of_nonneg_left h1 hκ.le
  have h8 := mul_le_mul_of_nonneg_left h2 hκ.le
  have h9 := E.lateF
  rw [mul_sub] at h6
  exact abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩

/-- All subcritical times at one site. -/
theorem Clock.additive_time (H : Clock L βc cG cS) {ε D : ℝ} {x : Pt} (hε : 0 < ε)
    (hD : 0 < D) (E : Ends L βc ε D x) (hx : 2 ≤ rad x) (hκ : 0 < amplitudeFactor L (rad x))
    {t : ℝ} (ht : 0 < t) :
    |amplitudeFactor L (rad x) * relTau L x t - profileF (rad x / len L t)| ≤ 6 * ε := by
  have hUp := gaugeU_pos hx
  have hx0 : 0 < rad x := by linarith
  have hlt := H.len_pos ht
  rcases lt_or_ge t (hitTime L (rad x) + -D) with h | h
  · have h1 : relTau L x t ≤ relTau L x (hitTime L (rad x) + -D) :=
      div_le_div_of_nonneg_right (H.tau_mono_time ht.le h.le x) hUp.le
    have h2 := E.rec_early t ⟨ht, h.le⟩
    have h3 : profileF (rad x / len L t) ≤ profileF (rad x / len L (hitTime L (rad x) + -D)) :=
      profileF_anti (by have := H.len_pos E.early_pos; positivity)
        (div_le_div_of_nonneg_left hx0.le hlt h2)
    have h4 := profileF_nonneg (rad x / len L t)
    have h5 : 0 ≤ amplitudeFactor L (rad x) * relTau L x t :=
      mul_nonneg hκ.le (relTau_nonneg L hx _)
    have h6 := mul_le_mul_of_nonneg_left h1 hκ.le
    have h7 := E.early
    have h8 := E.earlyF
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_or_gt t (hitTime L (rad x) + D) with h' | h'
  · have h1 := E.mid (t - hitTime L (rad x)) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel] at h1
    exact h1.trans (by linarith)
  · refine E.after hD hκ ?_ ?_ (profileF_anti (by positivity) ?_)
      (profileF_anti le_rfl (by positivity))
    · exact div_le_div_of_nonneg_right (H.tau_mono_time E.late_pos.le h'.le x) hUp.le
    · refine div_le_div_of_nonneg_right ((modelLimits L H.hL).1 x ?_) hUp.le
      have h1 := H.sub_int t ht.le
      rw [Subcritical, H.crit] at h1
      exact (ENNReal.coe_lt_coe.1 h1).le
    · exact div_le_div_of_nonneg_left hx0.le (H.len_pos E.late_pos) (E.rec_late t h'.le)

theorem Clock.time_pos (H : Clock L βc cG cS) {β : ℝ≥0} (hβ : 0 < β) (hs : Subcritical L β) :
    0 < flowTime L β := by
  have h1 := flowTime_lt H.hL hs hβ
  have h2 : Subcritical L 0 := lt_of_le_of_lt (by simp) hs
  exact (flowTime_nonneg (ofReal_lt_critical h2)).trans_lt h1

/-- Source: `tp:integrate`. -/
theorem Clock.additive (H : Clock L βc cG cS) {α C c η t₁ r₁ C' c' η' t₁' r₁' : ℝ}
    (hα : 0 < α) (hD : DiffBound L α C c η t₁ r₁) (hU : UpBound L βc C' c' η' t₁' r₁') :
    AdditiveForm L βc := by
  intro ε₀ hε₀
  obtain ⟨D, hD0, hE⟩ := H.ends hα hD hU (by positivity : 0 < ε₀ / 8)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE.and H.amplitudeFactor_bounds)
  refine ⟨max R₀ 2, le_max_right _ _, fun x hx β hβ => ?_⟩
  have hx2 : 2 ≤ rad x := (le_max_right _ _).trans hx
  obtain ⟨hE, hκ, -⟩ := hR₀ (rad x) ((le_max_left _ _).trans hx)
  have E := hE x rfl
  rcases eq_or_lt_of_le (zero_le : 0 ≤ β) with hβ0 | hβ0
  · subst hβ0
    simp [radialProfile, rescaledTau, tau_zero H.hL H.pos H.crit hx2, hε₀]
  rw [rescaledTau_eq L β hx2]
  have goal6 : 6 * (ε₀ / 8) < ε₀ := by linarith
  refine lt_of_le_of_lt ?_ goal6
  rcases eq_or_lt_of_le hβ with hβc | hβc
  · have hp : radialProfile L β (rad x) = profileF 0 := by
      rw [radialProfile, ite_eq_right hβ0.ne', scaledRadius, H.crit, hβc]
      simp
    rw [hp, hβc]
    have hl := H.len_pos E.late_pos
    refine E.after hD0 hκ ?_ le_rfl (profileF_anti le_rfl (by positivity)) le_rfl
    refine div_le_div_of_nonneg_right ((modelLimits L H.hL).1 x ?_) (gaugeU_pos hx2).le
    have h1 := H.sub_int _ E.late_pos.le
    rw [Subcritical, H.crit] at h1
    exact (ENNReal.coe_lt_coe.1 h1).le
  · have hsub : Subcritical L β := by
      rw [Subcritical, H.crit]
      exact ENNReal.coe_lt_coe.2 hβc
    obtain ⟨-, hti⟩ := H.int_time β hsub
    have h := H.additive_time (by positivity) hD0 E hx2 hκ (H.time_pos hβ0 hsub)
    rw [relTau, len, hti] at h
    rwa [radialProfile, ite_eq_right hβ0.ne', scaledRadius, ite_eq_right hsub.ne]

end Z6.TwoPoint.Main
end
