module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Model
public import Z6.TwoPoint.Switching
public import Z6.TwoPoint.Inputs
public import Z6.Proofs.SeparatedTripleDampedTransportAux4

/-!
# The clock at a fixed range

`Clock L βc cG cS` collects the facts on the inverse `intAt`, on `len` and on `hitTime` used in the
integration in time. Also the elementary facts on the gauge `U`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-- Everything about the time change at a fixed range. -/
structure Clock (L : ℕ) (βc : ℝ≥0) (cG cS : ℝ) : Prop where
  hL : 1 ≤ L
  crit : criticalIntensity L = βc
  pos : 0 < βc
  cG_pos : 0 < cG
  cS_pos : 0 < cS
  amp : SAmplitude L βc cS
  sub_int : ∀ t : ℝ, 0 ≤ t → Subcritical L (intAt L t)
  time_int : ∀ t : ℝ, 0 ≤ t → flowTime L (intAt L t) = t
  mono_int : ∀ s t : ℝ, 0 ≤ s → s ≤ t → intAt L s ≤ intAt L t
  int_time : ∀ β : ℝ≥0, Subcritical L β → 0 ≤ flowTime L β ∧ intAt L (flowTime L β) = β
  int_lim : Tendsto (intAt L) atTop (𝓝[<] βc)
  G_lim : Tendsto (fun t : ℝ => flowG L (intAt L t) * t ^ (2 / 7 : ℝ)) atTop (𝓝 cG)
  S_lim : Tendsto (fun t : ℝ => flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) atTop (𝓝 cS)
  len_diff : ∀ t : ℝ, 0 < t → ContDiffAt ℝ 1 (len L) t
  slope : ∀ᶠ t : ℝ in atTop, 0 < len L t ∧
    ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t
  hit_uniq : ∀ᶠ r : ℝ in atTop, ∃! t : ℝ, 0 < t ∧ len L t = r
  hit_lim : Tendsto (fun r : ℝ => hitTime L r / (2 * Real.log r)) atTop (𝓝 1)
  runS_lim : ∀ c : ℝ, SAmplitude L βc c →
    Tendsto (fun r : ℝ => runS L r * (2 * Real.log r) ^ (1/21 : ℝ)) atTop (𝓝 c)

theorem lim_of_equiv {l : Filter ℝ} {f : ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ t in l, 0 < t) (h : f ~[l] fun t => c * t ^ (-p)) :
    Tendsto (fun t => f t * t ^ p) l (𝓝 c) := by
  have hz : ∀ᶠ t in l, c * t ^ (-p) ≠ 0 := by
    filter_upwards [hl] with t ht
    positivity
  have h1 := (isEquivalent_iff_tendsto_one hz).1 h
  have h2 := h1.const_mul c
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hl] with t ht
  have hp : t ^ p ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [Real.rpow_neg ht.le]
  field_simp

/-- For all large ranges the clock facts hold. Source: `tp:clock`. -/
theorem eventually_clock :
    ∀ᶠ L : ℕ in atTop, ∃ βc : ℝ≥0, ∃ cG cS : ℝ, Clock L βc cG cS := by
  obtain ⟨L₀, h₀⟩ := logarithmic_corrections
  filter_upwards [lateScales, eventually_ge_atTop L₀, eventually_ge_atTop 1] with L hs hL0 hL
  obtain ⟨βc, hc, hp, cG, cV, cS, hG, hV, hS, -, -, -, -, hGe, -, hSe⟩ := h₀ L hL0
  obtain ⟨h1, h2, -, -, h5, h6, h7, h8⟩ := hs
  have inv : ∀ β : ℝ≥0, Subcritical L β → 0 ≤ flowTime L β ∧ intAt L (flowTime L β) = β :=
    fun β hβ =>
    ⟨flowTime_nonneg (ofReal_lt_critical hβ), intAt_flowTime hL hβ⟩
  have mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → intAt L s ≤ intAt L t := fun s t hs h => intAt_mono hL hs h
  have lim : Tendsto (intAt L) atTop (𝓝[<] βc) := tendsto_intAt hL hc
  have amp : SAmplitude L βc cS := by
    refine ⟨hS, ?_⟩
    simpa only [flowS_coe, flowTime_coe] using hSe
  have tm : ∀ᶠ t : ℝ in atTop, flowTime L (intAt L t) = t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (h1 t ht).2
  have cpos : ∀ᶠ t : ℝ in atTop, 0 < intAt L t := by
    have := tendsto_nhds_of_tendsto_nhdsWithin lim
    exact this.eventually (lt_mem_nhds hp)
  refine ⟨βc, cG, cS, ?_⟩
  refine
    { hL := hL, crit := hc, pos := hp, cG_pos := hG, cS_pos := hS, amp := amp
      sub_int := fun t ht => (h1 t ht).1
      time_int := fun t ht => (h1 t ht).2
      mono_int := mono, int_time := inv, int_lim := lim
      G_lim := ?_, S_lim := ?_, len_diff := h2, slope := h5, hit_uniq := h6
      hit_lim := h7, runS_lim := fun c h => h8 βc c hc h }
  · refine lim_of_equiv hG (eventually_gt_atTop 0) ?_
    have := hGe.comp_tendsto lim
    refine (this.congr_left ?_).congr_right ?_
    · filter_upwards [cpos] with t ht
      simp only [Function.comp]
      rw [flowG_coe L ht]
    · filter_upwards [tm] with t ht
      simp only [Function.comp]
      rw [← flowTime_coe, ht]
  · refine lim_of_equiv hS (eventually_gt_atTop 0) ?_
    have := amp.2.comp_tendsto lim
    refine this.congr_right ?_
    filter_upwards [tm] with t ht
    simp only [Function.comp]
    rw [ht]

namespace Clock

variable {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS)
include H

/-- The susceptibility at time `t`. -/
theorem chi {t : ℝ} (ht : 0 ≤ t) : chiReal L (intAt L t) = Real.exp t := chi_intAt H.hL ht

/-- The intensity at a positive time is positive. -/
theorem int_pos {t : ℝ} (ht : 0 < t) : 0 < intAt L t := intAt_pos H.hL ht

/-- The squared length at time `t`. -/
theorem len_sq {t : ℝ} (ht : 0 ≤ t) :
    len L t ^ 2 = flowS L (intAt L t) * Real.exp t := TwoPoint.len_sq H.hL ht

/-- The length is positive at positive times. -/
theorem len_pos {t : ℝ} (ht : 0 < t) : 0 < len L t := TwoPoint.len_pos H.hL ht

/-- The amplitude `S` is positive at positive times. -/
theorem S_pos {t : ℝ} (ht : 0 < t) : 0 < flowS L (intAt L t) := TwoPoint.S_pos H.hL ht

/-- The derivative of the rescaled two-point function. Source: `tp:crude`, step 2. -/
theorem hasDeriv_relTau {t : ℝ} (ht : 0 < t) (x : Pt) :
    HasDerivAt (relTau L x) (unitFactor L t (rad x) * scaledSigma L (intAt L t) x) t := by
  have h := ((joinLaw L H.hL (intAt L t) (H.int_pos ht) (H.sub_int t ht.le)).2.2.2 x).1
  rw [H.time_int t ht.le] at h
  have h2 := h.div_const (gaugeU (rad x))
  have hl := (H.len_pos ht).ne'
  refine h2.congr_deriv ?_
  change corrLength L (intAt L t) ≠ 0 at hl
  change _ = chiReal L (intAt L t) / (corrLength L (intAt L t) ^ 6 * gaugeU (rad x)) *
    (corrLength L (intAt L t) ^ 6 * sigmaLaw L (intAt L t) x)
  by_cases hU : gaugeU (rad x) = 0
  · simp [hU]
  · field_simp

theorem relTau_eq {t : ℝ} (ht : 0 < t) (x : Pt) :
    relTau L x t = unitFactor L t (rad x) * scaledMu L (intAt L t) x := by
  have hl := (H.len_pos ht).ne'
  have hχ := (chiReal_pos (TwoPoint.ofReal_lt_critical (H.sub_int t ht.le))).ne'
  rw [relTau, unitFactor, scaledMu, normalizedTwoPoint, tau]
  change corrLength L (intAt L t) ≠ 0 at hl
  change _ = _ / (corrLength L (intAt L t) ^ 6 * _) * _
  by_cases hU : gaugeU (rad x) = 0
  · simp [hU]
  · field_simp

theorem tau_mono_time {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Pt) :
    tau L (intAt L s) x ≤ tau L (intAt L t) x :=
  (modelLimits L H.hL).1 x (H.mono_int s t hs hst)

end Clock

/-! ### The gauge -/

theorem one_le_two_log {r : ℝ} (hr : 2 ≤ r) : 1 ≤ 2 * Real.log r := by
  have h := Real.log_two_gt_d9
  have h1 := Real.log_le_log (by norm_num) hr
  linarith

theorem gaugeU_pos {r : ℝ} (hr : 2 ≤ r) : 0 < gaugeU r := by
  have h := one_le_two_log hr
  have : 0 < r := by linarith
  unfold gaugeU
  positivity

theorem one_div_le_gaugeU {r : ℝ} (hr : 2 ≤ r) : 1 / r ^ 4 ≤ gaugeU r := by
  have : 0 < r := by linarith
  exact div_le_div_of_nonneg_right
    (Real.one_le_rpow (one_le_two_log hr) (by norm_num)) (by positivity)

theorem exp_le_gaugeU {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r → Real.exp (-c * r) ≤ C * gaugeU r := by
  refine ⟨24 / c ^ 4, by positivity, fun r hr => ?_⟩
  have h0 : 0 < r := by linarith
  have h := Real.pow_div_factorial_le_exp (c * r) (by positivity) 4
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24] at h
  calc Real.exp (-c * r) = (Real.exp (c * r))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    _ ≤ ((c * r) ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) h
    _ = 24 / c ^ 4 * (1 / r ^ 4) := by field_simp
    _ ≤ _ := by gcongr; exact one_div_le_gaugeU hr

theorem gaugeU_third {r z : ℝ} (hr : 6 ≤ r) (hz : r / 3 ≤ z) : gaugeU z ≤ 81 * gaugeU r := by
  have hr0 : 0 < r := by linarith
  have hz2 : 2 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hlr := one_le_two_log (by linarith : 2 ≤ r)
  have hlz := one_le_two_log hz2
  rcases le_total z r with h | h
  · have h1 : (2 * Real.log z) ^ (1 / 21 : ℝ) ≤ (2 * Real.log r) ^ (1 / 21 : ℝ) :=
      Real.rpow_le_rpow (by linarith)
        (by linarith [Real.log_le_log hz0 h]) (by norm_num)
    calc gaugeU z ≤ (2 * Real.log r) ^ (1 / 21 : ℝ) / (r / 3) ^ 4 := by
          unfold gaugeU; gcongr
      _ = 81 * gaugeU r := by unfold gaugeU; field_simp; norm_num
  · have he : Real.exp 1 ≤ r := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_div_self_antitoneOn he (he.trans h) h
    simp only at h1
    rw [div_le_div_iff₀ hz0 hr0] at h1
    have hq : 1 ≤ z / r := (one_le_div hr0).2 h
    have h2 : 2 * Real.log z ≤ 2 * Real.log r * (z / r) := by
      rw [← mul_div_assoc, le_div_iff₀ hr0]
      nlinarith
    have h3 : (2 * Real.log z) ^ (1 / 21 : ℝ) ≤
        (2 * Real.log r) ^ (1 / 21 : ℝ) * (z / r) ^ 4 := by
      calc _ ≤ (2 * Real.log r * (z / r)) ^ (1 / 21 : ℝ) :=
            Real.rpow_le_rpow (by linarith) h2 (by norm_num)
        _ = (2 * Real.log r) ^ (1 / 21 : ℝ) * (z / r) ^ (1 / 21 : ℝ) :=
            Real.mul_rpow (by linarith) (by positivity)
        _ ≤ _ := by
            gcongr
            calc (z / r) ^ (1 / 21 : ℝ) ≤ (z / r) ^ (4 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
              _ = (z / r) ^ 4 := by norm_cast
    have hU := gaugeU_pos (by linarith : 2 ≤ r)
    calc gaugeU z ≤ (2 * Real.log r) ^ (1 / 21 : ℝ) * (z / r) ^ 4 / z ^ 4 := by
          unfold gaugeU; gcongr
      _ = gaugeU r := by unfold gaugeU; field_simp
      _ ≤ 81 * gaugeU r := by linarith

/-! ### The supremum -/

theorem relTau_nonneg (L : ℕ) {x : Pt} (hx : 2 ≤ rad x) (t : ℝ) : 0 ≤ relTau L x t :=
  div_nonneg ENNReal.toReal_nonneg (gaugeU_pos hx).le

theorem Clock.bdd {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) {N : ℝ} (hN : 0 ≤ N) :
    BddAbove (range fun x : {x : Pt // 2 ≤ rad x} => relTau L x.val N) := by
  obtain ⟨C, c, hC, hc, h⟩ := (modelLimits L H.hL).2.2.1 _ (H.sub_int N hN)
  obtain ⟨K, hK, hU⟩ := exp_le_gaugeU hc
  refine ⟨C * K, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  simp only [relTau]
  rw [div_le_iff₀ (gaugeU_pos hx), mul_assoc]
  exact (h _ le_rfl x).trans (mul_le_mul_of_nonneg_left (hU _ hx) hC.le)

theorem one_le_supRel (L : ℕ) (N : ℝ) : 1 ≤ supRel L N := by
  have : 0 ≤ ⨆ (x : {x : Pt // 2 ≤ rad x}), relTau L x.val N :=
    Real.iSup_nonneg fun x => relTau_nonneg L x.2 N
  unfold supRel
  linarith

theorem Clock.relTau_le_supRel {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) {N : ℝ}
    (hN : 0 ≤ N) {x : Pt} (hx : 2 ≤ rad x) : relTau L x N ≤ supRel L N := by
  have := le_ciSup (H.bdd hN) ⟨x, hx⟩
  unfold supRel
  simp only at this
  linarith

/-- No boundedness is needed in this direction. -/
theorem supRel_le_of_forall {L : ℕ} {N K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : Pt, 2 ≤ rad x → relTau L x N ≤ K) :
    supRel L N ≤ 1 + K := by
  unfold supRel
  have := Real.iSup_le (fun x : {x : Pt // 2 ≤ rad x} => h x.1 x.2) hK
  linarith

end Z6.TwoPoint.Main
end
