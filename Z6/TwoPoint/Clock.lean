module

public import Z6.TwoPoint.Defs
import Z6.Assembly.FlowGFlowVBounds

/-!
# The clock and its inverse

The flow time `t = log χ` increases strictly on the subcritical interval, and `intAt L` is its
inverse. This file has the facts which need no information on late times: values, monotonicity, the
limit at criticality, and positivity and normalisation of the subcritical moments. They are shared
by all files of this directory.
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint

variable {L : ℕ}

/-! ### Subcritical moments -/

/-- Subcriticality in the real coordinate used by the flow variables. -/
theorem ofReal_lt_critical {β : ℝ≥0} (hs : Subcritical L β) :
    ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
  rwa [ENNReal.ofReal_coe_nnreal]

/-- The susceptibility is positive below criticality. -/
theorem chi_pos {β : ℝ≥0} (hs : Subcritical L β) : 0 < chiReal L β :=
    chiReal_pos (ofReal_lt_critical hs)

/-- The normalisation of cluster volumes is positive below criticality. -/
theorem zeta_pos {β : ℝ≥0} (hs : Subcritical L β) : 0 < zetaReal L β :=
  zero_lt_one.trans_le (one_le_zetaReal (ofReal_lt_critical hs))

/-- The normalised two-point function is a probability distribution. -/
theorem hasSum_mu {β : ℝ≥0} (hs : Subcritical L β) : HasSum (normalizedTwoPoint L β) 1 := by
  rw [← tsum_normalizedTwoPoint hs]
  exact (summable_normalizedTwoPoint hs).hasSum

/-- The normalised two-point function is at most one. -/
theorem mu_le_one {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) : normalizedTwoPoint L β x ≤ 1 :=
  le_hasSum (hasSum_mu hs) x fun y _ => normalizedTwoPoint_nonneg L β y

/-! ### The inverse clock -/

/-- The flow time increases strictly with the intensity. -/
theorem flowTime_lt (hL : 1 ≤ L) {a b : ℝ≥0} (hb : Subcritical L b) (h : a < b) :
    flowTime L a < flowTime L b := by
  have ha : Subcritical L a := lt_trans (ENNReal.coe_lt_coe.2 h) hb
  exact Real.log_lt_log (chi_pos ha) ((chi_bijection hL).1
    ⟨a.2, ofReal_lt_critical ha⟩ ⟨b.2, ofReal_lt_critical hb⟩ (NNReal.coe_lt_coe.2 h))

/-- The flow time is injective below criticality. -/
theorem flowTime_inj (hL : 1 ≤ L) {a b : ℝ≥0} (ha : Subcritical L a) (hb : Subcritical L b)
    (h : flowTime L a = flowTime L b) : a = b := by
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h (flowTime_lt hL hb h').ne
  · exact h'
  · exact absurd h (flowTime_lt hL ha h').ne'

/-- The defining property of the inverse clock. Source: `tp:clock`. -/
theorem intAt_spec (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    Subcritical L (intAt L t) ∧ flowTime L (intAt L t) = t := by
  have h := (chi_bijection hL).2.2
  have ht' : t ∈ Set.Ici (0 : ℝ) := ht
  rw [← h] at ht'
  obtain ⟨b, ⟨hb0, hb⟩, he⟩ := ht'
  refine Classical.epsilon_spec (p := fun β : ℝ≥0 => Subcritical L β ∧ flowTime L β = t)
    ⟨b.toNNReal, hb, ?_⟩
  rw [Real.coe_toNNReal b hb0, he]

/-- The inverse clock is a left inverse of the flow time below criticality. -/
theorem intAt_flowTime (hL : 1 ≤ L) {b : ℝ≥0} (hb : Subcritical L b) :
    intAt L (flowTime L b) = b := by
  obtain ⟨h1, h2⟩ := intAt_spec hL (flowTime_nonneg (ofReal_lt_critical hb))
  exact flowTime_inj hL h1 hb h2

/-- The flow time starts at zero. -/
theorem flowTime_zero (hL : 1 ≤ L) : flowTime L ((0 : ℝ≥0) : ℝ) = 0 := by
  obtain ⟨h1, h2⟩ := intAt_spec hL le_rfl
  rcases (zero_le (a := intAt L 0)).eq_or_lt with h | h
  · rw [h]; exact h2
  · have := flowTime_lt hL h1 h
    have h0 : Subcritical L 0 := lt_trans (ENNReal.coe_lt_coe.2 h) h1
    exact absurd (flowTime_nonneg (ofReal_lt_critical h0)) (not_le.2 (h2 ▸ this))

/-- The intensity at a positive time is positive. -/
theorem intAt_pos (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) : 0 < intAt L t := by
  refine pos_iff_ne_zero.2 fun h => ht.ne ?_
  rw [← (intAt_spec hL ht.le).2, h, flowTime_zero hL]

/-- The susceptibility at time `t` is `e^t`. -/
theorem chi_intAt (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t) : chiReal L (intAt L t) = Real.exp t := by
  obtain ⟨h1, h2⟩ := intAt_spec hL ht
  rw [← exp_flowTime (ofReal_lt_critical h1), h2]

/-- An intensity whose flow time is before `t` lies below the intensity at time `t`. -/
theorem lt_intAt (hL : 1 ≤ L) {b : ℝ≥0} {t : ℝ} (hb : Subcritical L b) (h : flowTime L b < t) :
    b < intAt L t := by
  have ht : 0 ≤ t := (flowTime_nonneg (ofReal_lt_critical hb)).trans h.le
  obtain ⟨h1, h2⟩ := intAt_spec hL ht
  refine lt_of_not_ge fun hle => ?_
  rcases hle.eq_or_lt with h' | h'
  · rw [h'] at h2; exact h.ne h2
  · have := flowTime_lt hL hb h'
    rw [h2] at this
    exact lt_asymm h this

/-- The inverse clock increases strictly. -/
theorem intAt_strictMono (hL : 1 ≤ L) :
    StrictMonoOn (fun t => (intAt L t : ℝ)) (Set.Ici 0) := fun _ hs _ _ hst =>
  NNReal.coe_lt_coe.2
    (lt_intAt hL (intAt_spec hL hs).1 ((intAt_spec hL hs).2.trans_lt hst))

/-- The inverse clock is monotone. -/
theorem intAt_mono (hL : 1 ≤ L) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : intAt L s ≤ intAt L t := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (lt_intAt hL (intAt_spec hL hs).1 ((intAt_spec hL hs).2.trans_lt h)).le

/-- The inverse clock tends to the critical intensity from below. -/
theorem tendsto_intAt (hL : 1 ≤ L) {βc : ℝ≥0} (hc : criticalIntensity L = βc) :
    Tendsto (intAt L) atTop (𝓝[<] βc) := by
  have hlt : ∀ᶠ t : ℝ in atTop, intAt L t < βc := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := (intAt_spec hL ht).1
    rw [Subcritical, hc] at h
    exact ENNReal.coe_lt_coe.1 h
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, hlt⟩
  · have hs : Subcritical L b := by rw [Subcritical, hc]; exact ENNReal.coe_lt_coe.2 hb
    filter_upwards [eventually_gt_atTop (flowTime L b)] with t ht
    exact lt_intAt hL hs ht
  · filter_upwards [hlt] with t ht using ht.trans hb

/-! ### The length along the clock -/

/-- The squared length is `S χ`. -/
theorem xiSq_eq {b : ℝ≥0} (hb : Subcritical L b) : xiSqReal L b = flowS L b * chiReal L b := by
  have := chi_pos hb
  rw [flowS]; field_simp

/-- The squared length at time `t` is `S e^t`. -/
theorem len_sq (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    len L t ^ 2 = flowS L (intAt L t) * Real.exp t := by
  rw [len, corrLength_sq, xiSq_eq (intAt_spec hL ht).1, chi_intAt hL ht]

/-- The amplitude `S` is positive at positive times. -/
theorem S_pos (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) : 0 < flowS L (intAt L t) :=
  flowS_pos hL (NNReal.coe_pos.2 (intAt_pos hL ht)) (ofReal_lt_critical (intAt_spec hL ht.le).1)

/-- The length is positive at positive times. -/
theorem len_pos (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) : 0 < len L t := by
  have h := len_sq hL ht.le
  have := S_pos hL ht
  exact lt_of_le_of_ne (corrLength_nonneg _ _) fun h0 => by
    rw [← h0] at h
    have : 0 < flowS L (intAt L t) * Real.exp t := by positivity
    simp at h; linarith

/-- If exactly one time has length `r`, then `hitTime L r` is that time. -/
theorem hitTime_spec {L : ℕ} {r : ℝ} (h : ∃! t : ℝ, 0 < t ∧ len L t = r) :
    0 < hitTime L r ∧ len L (hitTime L r) = r :=
  Classical.epsilon_spec (p := fun t : ℝ => 0 < t ∧ len L t = r) h.exists

end Z6.TwoPoint
end
