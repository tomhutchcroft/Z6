module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Switching.Cut
public import Z6.TwoPoint.Library
public import Z6.Assembly.FlowGFlowVBounds
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.SigmaOffLeInteractionMuConvolution

/-!
# The derivative of the two-point function as a contact law
Source: `tp:switch`.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

/-- The open side counts the selected separating bonds: each has one orientation. -/
theorem openTest_indicator (x : Pt) (B : Config → Pt → Pt → Prop) (ω : Config) :
    openTest x (fun σ u v => if B σ u v then 1 else 0) ω =
      (({e : Bond | e ∈ pivotalBonds ω 0 x ∧ ∃ u v : Pt, e.1 = s(u, v) ∧
        u ∈ cluster (Function.update ω e false) 0 ∧
        B (Function.update ω e false) u v} : Set Bond).encard : ℝ≥0∞) := by
  set E : Set Bond := {e : Bond | e ∈ pivotalBonds ω 0 x ∧ ∃ u v : Pt, e.1 = s(u, v) ∧
        u ∈ cluster (Function.update ω e false) 0 ∧ B (Function.update ω e false) u v} with hE
  set P : Set (Pt × Pt) := {p | ∃ h : p.1 ≠ p.2, bd p.1 p.2 h ∈ pivotalBonds ω 0 x ∧
    p.1 ∈ cluster (Function.update ω (bd p.1 p.2 h) false) 0 ∧
    B (Function.update ω (bd p.1 p.2 h) false) p.1 p.2} with hP
  have hinj : Set.InjOn (fun p : Pt × Pt => s(p.1, p.2)) P := by
    rintro ⟨u, v⟩ ⟨h, h1, h2, -⟩ ⟨u', v'⟩ ⟨h', h1', h2', -⟩ heq
    simp only at h h' h1 h2 h1' h2' heq
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hb : bd v u h' = bd u v h := Subtype.ext Sym2.eq_swap
      rw [hb] at h2'
      exact absurd h2' (pivotal_far h1 rfl h2).1
  have himg : (fun p : Pt × Pt => s(p.1, p.2)) '' P = Subtype.val '' E := by
    ext q
    constructor
    · rintro ⟨⟨u, v⟩, ⟨h, h1, h2, h3⟩, rfl⟩
      exact ⟨bd u v h, ⟨h1, u, v, rfl, h2, h3⟩, rfl⟩
    · rintro ⟨e, ⟨h1, u, v, huv, h2, h3⟩, rfl⟩
      have hne : u ≠ v := fun hh => e.2 (by rw [huv]; exact Sym2.mk_isDiag_iff.2 hh)
      have hb : bd u v hne = e := Subtype.ext huv.symm
      exact ⟨(u, v), ⟨hne, by rw [hb]; exact h1, by rw [hb]; exact h2, by rw [hb]; exact h3⟩,
        huv.symm⟩
  have hcard : E.encard = P.encard := by
    rw [← Subtype.val_injective.encard_image E, ← himg, hinj.encard_image]
  rw [hcard, ← ENNReal.tsum_set_one, tsum_subtype P (fun _ => (1 : ℝ≥0∞)), tsum_prod',
    openTest_eq]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  by_cases h : u ≠ v
  · rw [dite_eq_left h]
    unfold openTerm
    by_cases h1 : bd u v h ∈ pivotalBonds ω 0 x ∧
        u ∈ cluster (Function.update ω (bd u v h) false) 0
    · rw [ite_eq_left h1]
      beta_reduce
      by_cases h2 : B (Function.update ω (bd u v h) false) u v
      · rw [ite_eq_left h2, Set.indicator_of_mem]
        exact ⟨h, h1.1, h1.2, h2⟩
      · rw [ite_eq_right h2, Set.indicator_of_notMem]
        rintro ⟨h', -, -, h3⟩
        exact h2 h3
    · rw [ite_eq_right h1, Set.indicator_of_notMem]
      rintro ⟨h', h3, h4, -⟩
      exact h1 ⟨h3, h4⟩
  · rw [dite_eq_right h, Set.indicator_of_notMem]
    rintro ⟨h', -⟩
    exact h h'

theorem pivotalBonds_eq_empty {ω : Config} {x y : Pt} (h : y ∉ cluster ω x) :
    pivotalBonds ω x y = ∅ := by
  ext e
  simp [pivotalBonds, h]

theorem openTest_one (x : Pt) (ω : Config) :
    openTest x (fun _ _ _ => 1) ω = (pivotalDist ω 0 x : ℝ≥0∞) := by
  have h := openTest_indicator x (fun _ _ _ => True) ω
  simp only [ite_true] at h
  rw [h]
  have hset : ({e : Bond | e ∈ pivotalBonds ω 0 x ∧ ∃ u v : Pt, e.1 = s(u, v) ∧
        u ∈ cluster (Function.update ω e false) 0 ∧ True} : Set Bond) = pivotalBonds ω 0 x := by
    ext e
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨u, v, huv, hu, -⟩ := pivotal_ends h
    exact ⟨u, v, huv, hu, trivial⟩
  rw [hset, pivotalDist]
  have hf : (pivotalBonds ω 0 x).Finite := by
    by_cases hc : x ∈ cluster ω 0
    · exact pivotalBonds_finite hc
    · rw [pivotalBonds_eq_empty hc]; exact Set.finite_empty
  rw [← hf.cast_ncard_eq]
  simp

theorem lintegral_openTest_one (L : ℕ) (β : ℝ≥0) (x : Pt) :
    ∫⁻ ω, openTest x (fun _ _ _ => 1) ω ∂percolationMeasure L β =
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β := by
  rw [← lintegral_indicator (measurableSet_connected 0 x)]
  refine lintegral_congr fun ω => ?_
  rw [openTest_one]
  by_cases h : x ∈ cluster ω 0
  · rw [Set.indicator_of_mem (by exact h)]
  · rw [Set.indicator_of_notMem (by exact h), pivotalDist, pivotalBonds_eq_empty h]
    simp

theorem closedTest_one (L : ℕ) (x : Pt) (ω : Config) :
    closedTest L x (fun _ _ _ => 1) ω =
      if cluster ω 0 = cluster ω x then 0 else mergeRate L (cluster ω 0) (cluster ω x) := by
  unfold closedTest mergeRate
  simp only [mul_one]

/-- `∂_β χ = G χ²`. -/
theorem hasDerivAt_chi {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) :
    HasDerivAt (chiReal L) (flowG L β * chiReal L β ^ 2) (β : ℝ) := by
  have h := ((moment_generator hL hs).1 1 le_rfl).2
  have hfun : (fun b : ℝ => (volumeMoment L b.toNNReal 1).toReal) = chiReal L := by
    funext b
    rw [volumeMoment_one]; rfl
  rw [hfun] at h
  have hd := (h.differentiableWithinAt).hasDerivWithinAt
  have hn : Set.Ici (0 : ℝ) ∈ 𝓝 (β : ℝ) := Ici_mem_nhds (NNReal.coe_pos.2 hb)
  have h2 := hd.hasDerivAt hn
  have hc := (chi_pos hs).ne'
  have : derivWithin (chiReal L) (Set.Ici 0) (β : ℝ) = flowG L β * chiReal L β ^ 2 := by
    rw [flowG]; field_simp
  rwa [this] at h2

theorem hasDerivAt_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) :
    HasDerivAt (flowTime L) (flowG L β * chiReal L β) (β : ℝ) := by
  have h := (hasDerivAt_chi hL hb hs).log (chi_pos hs).ne'
  have hc := (chi_pos hs).ne'
  have he : flowG L β * chiReal L β ^ 2 / chiReal L β = flowG L β * chiReal L β := by
    field_simp
  rw [he] at h
  exact h

theorem sigmaLaw_eq_count {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) :
    sigmaLaw L β x = aBond L β * (∫⁻ ω, openTest x (fun _ _ _ => 1) ω
      ∂percolationMeasure L β).toReal / (flowG L β * chiReal L β ^ 2) := by
  have h := ((switching_lemma hL hb hs).2.1 x).2
  rw [sigmaLaw, h.derivWithin (uniqueDiffOn_Ici 0 _ β.2), lintegral_openTest_one]
  rfl

theorem openTest_one_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) :
    ∫⁻ ω, openTest x (fun _ _ _ => 1) ω ∂percolationMeasure L β < ⊤ := by
  rw [lintegral_openTest_one]
  exact ((switching_lemma hL hb hs).2.1 x).1

theorem closedTest_one_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) : ∫⁻ ω, closedTest L x (fun _ _ _ => 1) ω ∂percolationMeasure L β < ⊤ := by
  rw [← switch_mul hL hb hs x _ fun _ _ => measurable_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (openTest_one_lt_top hL hb hs x)

theorem pinnedMean_contact {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) :
    pinnedMean L β x (contact L) = (∫⁻ ω, closedTest L x (fun _ _ _ => 1) ω
      ∂percolationMeasure L β).toReal := by
  have hm := measurable_closedTest L x (fun _ _ _ => 1) fun _ _ => measurable_const
  rw [← integral_toReal hm.aemeasurable
    (ae_lt_top hm (closedTest_one_lt_top hL hb hs x).ne)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [closedTest_one]
  split_ifs <;> simp [contact]

theorem hasSum_sigma {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) :
    HasSum (sigmaLaw L β) 1 := by
  have hsw := (switching_lemma hL hb hs).2.2
  have hG := flowG_pos hL hs
  have hc := chi_pos hs
  have ha := aBond_pos hL hb
  have hsum : ∑' x : Pt, ∫⁻ ω, openTest x (fun _ _ _ => 1) ω ∂percolationMeasure L β =
      ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β := by
    have hm : ∀ x : Pt, Measurable fun ω : Config => openTest x (fun _ _ _ => 1) ω := by
      intro x
      simp_rw [openTest_eq]
      refine Measurable.tsum fun u => Measurable.tsum fun v => ?_
      by_cases h : u ≠ v
      · simpa [h] using measurable_openTerm x (fun _ _ _ => 1) (fun _ _ => measurable_const) u v h
      · simp [h]
    rw [← lintegral_tsum fun x => (hm x).aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [tsum_subtype (cluster ω 0) (fun x : Pt => (pivotalDist ω 0 x : ℝ≥0∞))]
    refine tsum_congr fun x => ?_
    rw [openTest_one]
    by_cases h : x ∈ cluster ω 0
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, pivotalDist, pivotalBonds_eq_empty h]; simp
  have hfin := hsw.1
  have hval := hsw.2
  rw [← hsum] at hfin hval
  have hs1 : HasSum (fun x : Pt => (∫⁻ ω, openTest x (fun _ _ _ => 1) ω
      ∂percolationMeasure L β).toReal) (∑' x : Pt, ∫⁻ ω, openTest x (fun _ _ _ => 1) ω
      ∂percolationMeasure L β).toReal := by
    rw [ENNReal.tsum_toReal_eq fun x => (openTest_one_lt_top hL hb hs x).ne]
    exact ENNReal.hasSum_toReal hfin.ne
  have hs2 := (hs1.mul_left (aBond L β)).div_const (flowG L β * chiReal L β ^ 2)
  have hv : (∑' x : Pt, ∫⁻ ω, openTest x (fun _ _ _ => 1) ω ∂percolationMeasure L β).toReal =
      flowG L β * chiReal L β / aBond L β * chiReal L β := by
    exact (div_eq_iff hc.ne').1 hval
  rw [hv] at hs2
  have hone : aBond L β * (flowG L β * chiReal L β / aBond L β * chiReal L β) /
      (flowG L β * chiReal L β ^ 2) = 1 := by field_simp
  rw [hone] at hs2
  exact hs2.congr_fun fun x => sigmaLaw_eq_count hL hb hs x

theorem sigma_eq_pinnedMean {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) :
    sigmaLaw L β x = pinnedMean L β x (contact L) / (flowG L β * chiReal L β ^ 2) := by
  rw [pinnedMean_contact hL hb hs, ← switch_mul hL hb hs x _ fun _ _ => measurable_const,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (aBond_pos hL hb).le, sigmaLaw_eq_count hL hb hs]

theorem subcritical_zero {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) : Subcritical L 0 :=
  lt_of_le_of_lt (by simp) hs

theorem flowTime_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) :
    0 < flowTime L β :=
  lt_of_le_of_lt (flowTime_nonneg (ofReal_lt_critical (subcritical_zero hs))) (flowTime_lt hL hs hb)

theorem hasDerivAt_intAt {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) :
    HasDerivAt (fun t => (intAt L t : ℝ)) (flowG L β * chiReal L β)⁻¹ (flowTime L β) := by
  have hpos := flowTime_pos hL hb hs
  have hcont : ContinuousAt (fun t => (intAt L t : ℝ)) (flowTime L β) := by
    refine (intAt_strictMono hL).continuousAt_of_image_mem_nhds (Ici_mem_nhds hpos) ?_
    rw [intAt_flowTime hL hs]
    have hopen : {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} ∈ 𝓝 (β : ℝ) :=
      (isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)).mem_nhds
        ⟨NNReal.coe_pos.2 hb, ofReal_lt_critical hs⟩
    refine mem_of_superset hopen fun b hb' => ?_
    have hsb : Subcritical L b.toNNReal := hb'.2
    refine ⟨flowTime L b.toNNReal, flowTime_nonneg (ofReal_lt_critical hsb), ?_⟩
    change (intAt L (flowTime L b.toNNReal) : ℝ) = b
    rw [intAt_flowTime hL hsb, Real.coe_toNNReal _ hb'.1.le]
  refine HasDerivAt.of_local_left_inverse (f := flowTime L) hcont ?_
    (mul_pos (flowG_pos hL hs) (chi_pos hs)).ne' ?_
  · rw [intAt_flowTime hL hs]; exact hasDerivAt_time hL hb hs
  · filter_upwards [Ioi_mem_nhds hpos] with t ht
    exact (intAt_spec hL (le_of_lt ht)).2

theorem hasDerivAt_tau {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) (x : Pt) :
    HasDerivAt (fun t => tau L (intAt L t) x) (chiReal L β * sigmaLaw L β x) (flowTime L β) := by
  have h := ((switching_lemma hL hb hs).2.1 x).2
  have hn : Set.Ici (0 : ℝ) ∈ 𝓝 (β : ℝ) := Ici_mem_nhds (NNReal.coe_pos.2 hb)
  have h1 := h.differentiableWithinAt.hasDerivWithinAt.hasDerivAt hn
  have h2 : HasDerivAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
      (derivWithin (fun b : ℝ => (twoPoint L b.toNNReal x).toReal) (Set.Ici 0) (β : ℝ))
      ((fun t => (intAt L t : ℝ)) (flowTime L β)) := by
    simp only [intAt_flowTime hL hs]; exact h1
  have h3 := h2.comp (flowTime L β) (hasDerivAt_intAt hL hb hs)
  have hG := (flowG_pos hL hs).ne'
  have hc := (chi_pos hs).ne'
  have he : derivWithin (fun b : ℝ => (twoPoint L b.toNNReal x).toReal) (Set.Ici 0) (β : ℝ) *
      (flowG L β * chiReal L β)⁻¹ = chiReal L β * sigmaLaw L β x := by
    rw [sigmaLaw]; field_simp
  rw [he] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [tau]

theorem sigma_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) :
    sigmaLaw L β x ≤ (flowG L β)⁻¹ * ∑' v : Pt, interaction L v * ∑' u : Pt,
        normalizedTwoPoint L β u * normalizedTwoPoint L β (x - v - u) := by
  obtain ⟨hsum, hle⟩ := sigmaOff_le_interaction_mu_convolution L hL β hs ∅ 0 x
  have hoff : sigmaOff L β ∅ 0 x = sigmaLaw L β x := by
    have : ∀ b : ℝ≥0, twoPointOff L b ∅ 0 x = twoPoint L b x := by
      intro b
      unfold twoPointOff twoPoint
      congr 1
      ext ω
      have hc : closeAt ∅ ω = ω := by funext e; simp [closeAt]
      simp [clusterOff, hc]
    simp only [sigmaOff, sigmaLaw, this]
  rw [hoff] at hle
  refine hle.trans (le_of_eq ?_)
  congr 1
  have hμ := normalizedTwoPoint_nonneg L β
  have hJ := Bridge.interaction_nonneg L
  have hprod : Summable (fun p : Pt × Pt => interaction L p.2 * normalizedTwoPoint L β (p.1 - p.2) *
      normalizedTwoPoint L β (x - 0 - p.1)) := by
    rw [summable_prod_of_nonneg fun p => mul_nonneg (mul_nonneg (hJ _) (hμ _)) (hμ _)]
    refine ⟨fun y => ?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun v => mul_nonneg (mul_nonneg (hJ _) (hμ _)) (hμ _))
        (fun v => ?_) (Bridge.summable_interaction L)
      have h1 : interaction L v * normalizedTwoPoint L β (y - v) ≤ interaction L v :=
        mul_le_of_le_one_right (hJ _) (mu_le_one hs _)
      exact (mul_le_of_le_one_right (mul_nonneg (hJ _) (hμ _)) (mu_le_one hs _)).trans h1
    · simpa only [tsum_mul_right] using hsum
  have hcomm := hprod.tsum_comm (f := fun (y v : Pt) =>
    interaction L v * normalizedTwoPoint L β (y - v) * normalizedTwoPoint L β (x - 0 - y))
  simp_rw [← tsum_mul_right]
  rw [← hcomm]
  refine tsum_congr fun v => ?_
  rw [← tsum_mul_left, ← (Equiv.addRight v).tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [show x - 0 - (u + v) = x - v - u by abel]
  ring

/-- Source: `tp:switch`. -/
theorem joinLaw_proof (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hb : 0 < β) (hs : Subcritical L β) :
    0 < flowG L β ∧
    HasDerivAt (flowTime L) (flowG L β * chiReal L β) (β : ℝ) ∧
    HasSum (sigmaLaw L β) 1 ∧ ∀ x : Pt,
    HasDerivAt (fun t => tau L (intAt L t) x)
      (chiReal L β * sigmaLaw L β x) (flowTime L β) ∧
    sigmaLaw L β x = pinnedMean L β x (contact L) / (flowG L β * chiReal L β ^ 2) ∧
    sigmaLaw L β x ≤ (flowG L β)⁻¹ *
      ∑' v : Pt, interaction L v * ∑' u : Pt,
        normalizedTwoPoint L β u * normalizedTwoPoint L β (x - v - u) :=
  ⟨flowG_pos hL hs, hasDerivAt_time hL hb hs, hasSum_sigma hL hb hs, fun x =>
    ⟨hasDerivAt_tau hL hb hs x, sigma_eq_pinnedMean hL hb hs x, sigma_le hL hs x⟩⟩

end Z6.TwoPoint.Switching
end
