module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lower.Small
public import Z6.TwoPoint.Lower.Kernel

/-!
# Comparison at one intensity and one displacement
Source: `tp:lower`. All inputs at late times are hypotheses here.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Lower

/-- A kernel summed over the sites of the clusters of `0` and `x`. -/
def pairSum (w : Pt → ℝ) (x : Pt) (ω : Config) : ℝ≥0∞ :=
  ∑' u : cluster ω 0, ∑' v : cluster ω x, ENNReal.ofReal (w ((v : Pt) - (u : Pt)))

theorem measurable_pairSum (w : Pt → ℝ) (x : Pt) : Measurable (pairSum w x) :=
  measurable_pair_sum x fun u v => ENNReal.ofReal (w (v - u))

/-- The clusters of the origin and of `x` are distinct. -/
def distinct (x : Pt) : Set Config := {ω | cluster ω 0 ≠ cluster ω x}

theorem measurableSet_distinct (x : Pt) : MeasurableSet (distinct x) :=
  measurableSet_cluster_ne 0 x

theorem lintegral_pairSum (L : ℕ) (β : ℝ≥0) (w : Pt → ℝ) (x : Pt) {P : Set Config}
    (hP : MeasurableSet P) :
    ∫⁻ ω, P.indicator (pairSum w x) ω ∂percolationMeasure L β =
      ∑' z : Pt × Pt, ENNReal.ofReal (w (z.2 - z.1)) * percolationMeasure L β
        (P ∩ {ω | z.1 ∈ cluster ω 0 ∧ z.2 ∈ cluster ω x}) := by
  have h := lintegral_pair_sum L β x (fun u v => ENNReal.ofReal (w (v - u))) hP
  rw [← tsum_prod (f := fun u v : Pt => ENNReal.ofReal (w (v - u)) *
    percolationMeasure L β (P ∩ {ω | u ∈ cluster ω 0 ∧ v ∈ cluster ω x}))] at h
  exact h

/-- A termwise bound by a summable real family. -/
theorem toReal_tsum_le {ι : Type*} (F : ι → ℝ≥0∞) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : Summable f) (h : ∀ i, F i ≤ ENNReal.ofReal (f i)) :
    ∑' i, F i ≠ ⊤ ∧ (∑' i, F i).toReal ≤ ∑' i, f i := by
  have h1 : ∑' i, F i ≤ ENNReal.ofReal (∑' i, f i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf hs]
    exact (CompleteLattice.summable (α := ℝ≥0∞)).tsum_le_tsum h CompleteLattice.summable
  exact ⟨(h1.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hf) h1⟩

theorem prob_eq_ofReal {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (E : Set Config) :
    percolationMeasure L β E = ENNReal.ofReal (chiReal L β *
      ((percolationMeasure L β E).toReal / chiReal L β)) := by
  rw [mul_div_cancel₀ _ (chiReal_pos (ofReal_lt_critical hs)).ne',
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem summable_weighted {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) (w : Pt → ℝ) (M : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hM : ∀ z, w z ≤ M) (f : Pt × Pt → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hfμ : ∀ z, f z ≤ normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2)) :
    Summable fun z : Pt × Pt => w (z.2 - z.1) * f z :=
  Summable.of_nonneg_of_le (fun z => mul_nonneg (hw _) (hf z))
    (fun z => mul_le_mul (hM _) (hfμ z) (hf z) ((hw 0).trans (hM 0)))
    ((hasSum_mu_prod hs x).summable.mul_left M)

/-- A normalized expectation over distinct clusters, from a bound on its pair probabilities. -/
theorem weighted_expectation_le {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt)
    (w : Pt → ℝ) (M : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hM : ∀ z, w z ≤ M) {P : Set Config} (hP : MeasurableSet P)
    (f : Pt × Pt → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hfμ : ∀ z, f z ≤ normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2))
    (h : ∀ z : Pt × Pt, percolationMeasure L β
      (P ∩ {ω | z.1 ∈ cluster ω 0 ∧ z.2 ∈ cluster ω x}) ≤
        ENNReal.ofReal (chiReal L β ^ 2 * f z)) :
    ∫⁻ ω, P.indicator (pairSum w x) ω ∂percolationMeasure L β ≠ ⊤ ∧
    (∫⁻ ω, P.indicator (pairSum w x) ω ∂percolationMeasure L β).toReal ≤
      chiReal L β ^ 2 * ∑' z : Pt × Pt, w (z.2 - z.1) * f z := by
  rw [lintegral_pairSum L β w x hP, ← tsum_mul_left]
  refine toReal_tsum_le _ _ (fun z => mul_nonneg (sq_nonneg _) (mul_nonneg (hw _) (hf z)))
    ((summable_weighted hs x w M hw hM f hf hfμ).mul_left _) fun z => ?_
  calc _ ≤ ENNReal.ofReal (w (z.2 - z.1)) * ENNReal.ofReal (chiReal L β ^ 2 * f z) :=
        mul_le_mul' le_rfl (h z)
    _ = _ := by rw [← ENNReal.ofReal_mul (hw _)]; congr 1; ring

theorem distinct_inter (x : Pt) (z : Pt × Pt) :
    distinct x ∩ {ω | z.1 ∈ cluster ω 0 ∧ z.2 ∈ cluster ω x} = pairEvent x z.1 z.2 := by
  ext ω
  simp only [distinct, pairEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Exact value over all distinct clusters. -/
theorem distinct_expectation {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) (w : Pt → ℝ)
    (M : ℝ) (hw : ∀ z, 0 ≤ w z) (hM : ∀ z, w z ≤ M) :
    ∫⁻ ω, (distinct x).indicator (pairSum w x) ω ∂percolationMeasure L β ≠ ⊤ ∧
    (∫⁻ ω, (distinct x).indicator (pairSum w x) ω ∂percolationMeasure L β).toReal =
      chiReal L β ^ 2 * ∑' z : Pt × Pt, w (z.2 - z.1) *
        ((percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2) := by
  have hχ := chiReal_pos (ofReal_lt_critical hs)
  refine ⟨(weighted_expectation_le hs x w M hw hM (measurableSet_distinct x)
    (fun z => (percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2)
    (fun z => by positivity) (fun z => pairEvent_real_le L β x z.1 z.2) fun z => ?_).1, ?_⟩
  · rw [distinct_inter, mul_div_cancel₀ _ (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [lintegral_pairSum L β w x (measurableSet_distinct x), ENNReal.tsum_toReal_eq
      fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [distinct_inter, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _)]
    field_simp

/-- The part where the cluster of the origin is small. -/
theorem small_left {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) (w : Pt → ℝ) (M h : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hM : ∀ z, w z ≤ M) :
    let P := distinct x ∩ {ω | cluster ω 0 ∈ smallShapes L β h}
    ∫⁻ ω, P.indicator (pairSum w x) ω ∂percolationMeasure L β ≠ ⊤ ∧
    (∫⁻ ω, P.indicator (pairSum w x) ω ∂percolationMeasure L β).toReal ≤
      chiReal L β ^ 2 * ∑' z : Pt × Pt, w (z.2 - z.1) *
        (smallLaw L β h z.1 * normalizedTwoPoint L β (x - z.2)) := by
  intro P
  have hχ := chiReal_pos (ofReal_lt_critical hs)
  refine weighted_expectation_le hs x w M hw hM ((measurableSet_distinct x).inter
    (Bridge.measurable_cluster 0 (measurableSet_smallShapes L β h)))
    (fun z => smallLaw L β h z.1 * normalizedTwoPoint L β (x - z.2))
    (fun z => mul_nonneg (smallLaw_nonneg L β h _) (normalizedTwoPoint_nonneg L β _))
    (fun z => mul_le_mul_of_nonneg_right (smallLaw_le L β h _)
      (normalizedTwoPoint_nonneg L β _)) fun z => ?_
  refine (measure_mono fun ω hω => ?_).trans ((exposure hs 0 x z.1 z.2
    (smallShapes L β h)).trans ?_)
  · exact ⟨⟨hω.2.1, hω.1.2⟩, hω.2.2, hω.1.1⟩
  · rw [prob_mem_cluster, prob_eq_ofReal hs {ω | z.1 ∈ cluster ω 0 ∧ _},
      show twoPoint L β (x - z.2) = ENNReal.ofReal (chiReal L β *
        normalizedTwoPoint L β (x - z.2)) from prob_eq_ofReal hs _,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [smallLaw]
    ring

/-- The part where the cluster of the target is small. -/
theorem small_right {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) (w : Pt → ℝ) (M h : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hM : ∀ z, w z ≤ M) :
    let P := distinct x ∩ {ω | cluster ω x ∈ smallShapes L β h}
    ∫⁻ ω, P.indicator (pairSum w x) ω ∂percolationMeasure L β ≠ ⊤ ∧
    (∫⁻ ω, P.indicator (pairSum w x) ω ∂percolationMeasure L β).toReal ≤
      chiReal L β ^ 2 * ∑' z : Pt × Pt, w (z.2 - z.1) *
        (normalizedTwoPoint L β z.1 * smallLaw L β h (z.2 - x)) := by
  intro P
  have hχ := chiReal_pos (ofReal_lt_critical hs)
  refine weighted_expectation_le hs x w M hw hM ((measurableSet_distinct x).inter
    (Bridge.measurable_cluster x (measurableSet_smallShapes L β h)))
    (fun z => normalizedTwoPoint L β z.1 * smallLaw L β h (z.2 - x))
    (fun z => mul_nonneg (normalizedTwoPoint_nonneg L β _) (smallLaw_nonneg L β h _))
    (fun z => mul_le_mul_of_nonneg_left ?_ (normalizedTwoPoint_nonneg L β _)) fun z => ?_
  · rw [← normalizedTwoPoint_neg L β (x - z.2), neg_sub]
    exact smallLaw_le L β h _
  refine (measure_mono fun ω hω => ?_).trans ((exposure hs x 0 z.2 z.1
    (smallShapes L β h)).trans ?_)
  · exact ⟨⟨hω.2.2, hω.1.2⟩, hω.2.1, Ne.symm hω.1.1⟩
  · rw [prob_small_shift, prob_eq_ofReal hs {ω | z.2 - x ∈ cluster ω 0 ∧ _},
      show percolationMeasure L β {ω | z.1 ∈ cluster ω 0} = ENNReal.ofReal (chiReal L β *
        normalizedTwoPoint L β z.1) from prob_eq_ofReal hs _,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [smallLaw]
    ring

/-- The distinct clusters above the size cutoff. -/
def bigEvent (L : ℕ) (β : ℝ≥0) (h : ℝ) (x : Pt) : Set Config :=
  distinct x ∩ {ω | BothLarge L β h (cluster ω 0) (cluster ω x)}

theorem measurableSet_bigEvent (L : ℕ) (β : ℝ≥0) (h : ℝ) (x : Pt) :
    MeasurableSet (bigEvent L β h x) := by
  have h1 : MeasurableSet {ω : Config | h ≤ normalizedVolume L β (cluster ω 0)} :=
    measurableSet_le measurable_const
      ((measurable_encard_cluster 0).ennreal_toReal.div_const _)
  have h2 : MeasurableSet {ω : Config | h ≤ normalizedVolume L β (cluster ω x)} :=
    measurableSet_le measurable_const
      ((measurable_encard_cluster x).ennreal_toReal.div_const _)
  exact (measurableSet_distinct x).inter (h1.inter h2)

/-- What survives both size cutoffs. -/
theorem big_expectation_ge {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) (w : Pt → ℝ) (M h : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hM : ∀ z, w z ≤ M) :
    ∫⁻ ω, (bigEvent L β h x).indicator (pairSum w x) ω ∂percolationMeasure L β ≠ ⊤ ∧
    chiReal L β ^ 2 * ((∑' z : Pt × Pt, w (z.2 - z.1) *
        ((percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2)) -
      (∑' z : Pt × Pt, w (z.2 - z.1) *
        (smallLaw L β h z.1 * normalizedTwoPoint L β (x - z.2))) -
      ∑' z : Pt × Pt, w (z.2 - z.1) *
        (normalizedTwoPoint L β z.1 * smallLaw L β h (z.2 - x))) ≤
    (∫⁻ ω, (bigEvent L β h x).indicator (pairSum w x) ω ∂percolationMeasure L β).toReal := by
  classical
  obtain ⟨f0, e0⟩ := distinct_expectation hs x w M hw hM
  obtain ⟨f1, e1⟩ := small_left hs x w M h hw hM
  obtain ⟨f2, e2⟩ := small_right hs x w M h hw hM
  have hm := measurable_pairSum w x
  have hm1 : MeasurableSet (distinct x ∩ {ω | cluster ω 0 ∈ smallShapes L β h}) :=
    (measurableSet_distinct x).inter
      (Bridge.measurable_cluster 0 (measurableSet_smallShapes L β h))
  have f3 : ∫⁻ ω, (bigEvent L β h x).indicator (pairSum w x) ω ∂percolationMeasure L β ≠ ⊤ := by
    refine ((lintegral_mono fun ω => ?_).trans_lt f0.lt_top).ne
    exact Set.indicator_le_indicator_of_subset (Set.inter_subset_left) (fun _ => zero_le) ω
  refine ⟨f3, ?_⟩
  have hle : ∫⁻ ω, (distinct x).indicator (pairSum w x) ω ∂percolationMeasure L β ≤
      ∫⁻ ω, (bigEvent L β h x).indicator (pairSum w x) ω ∂percolationMeasure L β +
      (∫⁻ ω, (distinct x ∩ {ω | cluster ω 0 ∈ smallShapes L β h}).indicator (pairSum w x) ω
          ∂percolationMeasure L β +
        ∫⁻ ω, (distinct x ∩ {ω | cluster ω x ∈ smallShapes L β h}).indicator (pairSum w x) ω
          ∂percolationMeasure L β) := by
    rw [← lintegral_add_left (hm.indicator hm1),
      ← lintegral_add_left (hm.indicator (measurableSet_bigEvent L β h x))]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ distinct x
    · rw [Set.indicator_of_mem hω]
      by_cases h1 : cluster ω 0 ∈ smallShapes L β h
      · rw [Set.indicator_of_mem
          (show ω ∈ distinct x ∩ {ω | cluster ω 0 ∈ smallShapes L β h} from ⟨hω, h1⟩)]
        exact le_self_add.trans le_add_self
      · by_cases h2 : cluster ω x ∈ smallShapes L β h
        · rw [Set.indicator_of_mem
            (show ω ∈ distinct x ∩ {ω | cluster ω x ∈ smallShapes L β h} from ⟨hω, h2⟩)]
          exact le_add_self.trans le_add_self
        · rw [Set.indicator_of_mem (show ω ∈ bigEvent L β h x from
            ⟨hω, not_lt.1 h1, not_lt.1 h2⟩)]
          exact le_self_add
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f3, ENNReal.add_ne_top.2 ⟨f1, f2⟩⟩) hle
  rw [ENNReal.toReal_add f3 (ENNReal.add_ne_top.2 ⟨f1, f2⟩), ENNReal.toReal_add f1 f2, e0] at hle'
  linarith

end Z6.TwoPoint.Lower
end
