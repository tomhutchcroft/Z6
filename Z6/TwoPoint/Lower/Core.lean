module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lower.Compare

/-!
# The scaled merger law against the independent smoothing
Source: `tp:lower`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Lower

theorem interaction_le_one (L : ℕ) (z : Pt) : interaction L z ≤ 1 := by
  unfold interaction
  split_ifs
  · exact Nat.cast_inv_le_one _
  · exact zero_le_one

theorem contact_cluster (L : ℕ) (x : Pt) (ω : Config) :
    contact L (cluster ω 0) (cluster ω x) = (pairSum (interaction L) x ω).toReal := rfl

theorem approxContact_cluster (L : ℕ) (β : ℝ≥0) (d : ℝ) (hsum : Summable (lat d (corrLength L β)))
    (x : Pt) (ω : Config) :
    approxContact L β d (cluster ω 0) (cluster ω x) =
      (pairSum (lat d (corrLength L β)) x ω).toReal / zetaReal L β ^ 2 := by
  have h1 : ∀ u : Pt, Summable fun v : cluster ω x =>
      lat d (corrLength L β) ((v : Pt) - u) := fun u =>
    ((Equiv.subRight u).summable_iff.2 hsum).subtype _
  have h2 : ∀ u : Pt, ∑' v : cluster ω x,
      ENNReal.ofReal (lat d (corrLength L β) ((v : Pt) - u)) ≠ ⊤ := fun u => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => lat_nonneg _ _ _) (h1 u)]
    exact ENNReal.ofReal_ne_top
  unfold approxContact pairSum
  rw [ENNReal.tsum_toReal_eq fun u : cluster ω 0 => h2 u]
  congr 1
  refine tsum_congr fun u => ?_
  rw [ENNReal.tsum_toReal_eq fun v => ENNReal.ofReal_ne_top]
  exact tsum_congr fun v => (ENNReal.toReal_ofReal (lat_nonneg _ _ _)).symm

theorem integrable_indicator_toReal {L : ℕ} {β : ℝ≥0} {f : Config → ℝ≥0∞} (hf : Measurable f)
    {P : Set Config} (hP : MeasurableSet P)
    (h : ∫⁻ ω, P.indicator f ω ∂percolationMeasure L β ≠ ⊤) :
    Integrable (P.indicator fun ω => (f ω).toReal) (percolationMeasure L β) ∧
    ∫ ω, P.indicator (fun ω => (f ω).toReal) ω ∂percolationMeasure L β =
      (∫⁻ ω, P.indicator f ω ∂percolationMeasure L β).toReal := by
  have e : (P.indicator fun ω => (f ω).toReal) = fun ω => (P.indicator f ω).toReal := by
    funext ω
    by_cases hω : ω ∈ P <;> simp [hω]
  rw [e]
  exact ⟨integrable_toReal_of_lintegral_ne_top (hf.indicator hP).aemeasurable h,
    integral_toReal (hf.indicator hP).aemeasurable (ae_lt_top (hf.indicator hP) h)⟩

/-- Source: `tp:lower`, before the size cutoffs and the loss are estimated. -/
theorem scaledSigma_ge {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (hG : 0 < flowG L β)
    (hξ : 0 < corrLength L β)
    {d : ℝ} (hd : 0 < d) (hsum : Summable (lat d (corrLength L β))) (h ε : ℝ) (x : Pt)
    (hjoin : sigmaLaw L β x = pinnedMean L β x (contact L) / (flowG L β * chiReal L β ^ 2))
    (hpin : corrLength L β ^ 6 / (contactMult L β * chiReal L β) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then
          |rescaledContact L β A B - approxContact L β d A B| else 0) ≤ ε) :
    (∑' z : Pt × Pt, lat d (corrLength L β) (z.2 - z.1) *
        ((percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2)) -
      (∑' z : Pt × Pt, lat d (corrLength L β) (z.2 - z.1) *
        (smallLaw L β h z.1 * normalizedTwoPoint L β (x - z.2))) -
      (∑' z : Pt × Pt, lat d (corrLength L β) (z.2 - z.1) *
        (normalizedTwoPoint L β z.1 * smallLaw L β h (z.2 - x))) - ε ≤ scaledSigma L β x := by
  set P := percolationMeasure L β with hPdef
  have hχ := chiReal_pos (ofReal_lt_critical hs)
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (ofReal_lt_critical hs))
  set ξ := corrLength L β with hξdef
  set S := pairSum (lat d ξ) x with hS
  set W := pairSum (interaction L) x with hW
  have hmult : 0 < contactMult L β := by unfold contactMult; rw [← hξdef]; positivity
  have hNE := measurableSet_distinct x
  have hBG := measurableSet_bigEvent L β h x
  obtain ⟨fW, -⟩ := distinct_expectation hs x (interaction L) 1 (Bridge.interaction_nonneg L)
    (interaction_le_one L)
  obtain ⟨fS, eS⟩ := big_expectation_ge hs x (lat d ξ) _ h (lat_nonneg d ξ) (lat_le hd hξ.le)
  obtain ⟨iW, -⟩ := integrable_indicator_toReal (measurable_pairSum (interaction L) x) hNE fW
  obtain ⟨iS, eS'⟩ := integrable_indicator_toReal (measurable_pairSum (lat d ξ) x) hBG fS
  let F1 : Config → ℝ := (distinct x).indicator fun ω => (W ω).toReal
  let F2 : Config → ℝ := (bigEvent L β h x).indicator fun ω => (S ω).toReal
  let a := contactMult L β / (flowG L β * chiReal L β)
  have ha : 0 < a := by positivity
  let F3 : Config → ℝ := (bigEvent L β h x).indicator fun ω =>
    |a * (W ω).toReal - (S ω).toReal / zetaReal L β ^ 2|
  have hF3 : pinnedMean L β x (fun A B => if BothLarge L β h A B then
      |rescaledContact L β A B - approxContact L β d A B| else 0) = ∫ ω, F3 ω ∂P := by
    unfold pinnedMean
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [F3]
    by_cases h1 : cluster ω 0 = cluster ω x
    · rw [ite_eq_left h1, Set.indicator_of_notMem fun h2 : ω ∈ bigEvent L β h x => h2.1 h1]
    · rw [ite_eq_right h1]
      by_cases h2 : BothLarge L β h (cluster ω 0) (cluster ω x)
      · rw [ite_eq_left h2, Set.indicator_of_mem (show ω ∈ bigEvent L β h x from ⟨h1, h2⟩),
          approxContact_cluster L β d hsum, rescaledContact, contact_cluster]
        congr 2
        simp only [a, W]; ring
      · rw [ite_eq_right h2, Set.indicator_of_notMem fun h3 : ω ∈ bigEvent L β h x => h2 h3.2]
  have hF1 : pinnedMean L β x (contact L) = ∫ ω, F1 ω ∂P := by
    unfold pinnedMean
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [F1]
    by_cases h1 : cluster ω 0 = cluster ω x
    · rw [ite_eq_left h1, Set.indicator_of_notMem fun h2 : ω ∈ distinct x => h2 h1]
    · rw [ite_eq_right h1, Set.indicator_of_mem (show ω ∈ distinct x from h1), contact_cluster]
  have hWm : Measurable fun ω => (W ω).toReal := (measurable_pairSum _ x).ennreal_toReal
  have hSm : Measurable fun ω => (S ω).toReal := (measurable_pairSum _ x).ennreal_toReal
  have hsub : bigEvent L β h x ⊆ distinct x := Set.inter_subset_left
  have hdom : Integrable (fun ω => a * F1 ω + F2 ω / zetaReal L β ^ 2) P :=
    (iW.const_mul a).add (iS.div_const _)
  have h3le : ∀ ω, |F3 ω| ≤ a * F1 ω + F2 ω / zetaReal L β ^ 2 := by
    intro ω
    by_cases h1 : ω ∈ bigEvent L β h x
    · simp only [F1, F2, F3, Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1), abs_abs]
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    · simp only [F1, F2, F3, Set.indicator_of_notMem h1, abs_zero, zero_div, add_zero]
      exact mul_nonneg ha.le (Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) ω)
  have iF3 : Integrable F3 P := by
    refine hdom.mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact ((((hWm.const_mul a).sub (hSm.div_const _)).abs).indicator hBG).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact h3le ω
  have hpt : ∀ ω, F2 ω / zetaReal L β ^ 2 - F3 ω ≤ a * F1 ω := by
    intro ω
    by_cases h1 : ω ∈ bigEvent L β h x
    · simp only [F1, F2, F3, Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1)]
      have := neg_abs_le (a * (W ω).toReal - (S ω).toReal / zetaReal L β ^ 2)
      linarith
    · simp only [F1, F2, F3, Set.indicator_of_notMem h1, zero_div, sub_zero]
      exact mul_nonneg ha.le (Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) ω)
  have hint := integral_mono ((iS.div_const (zetaReal L β ^ 2)).sub iF3) (iW.const_mul a) hpt
  have hint' : (∫ ω, F2 ω ∂P) / zetaReal L β ^ 2 - ∫ ω, F3 ω ∂P ≤ a * ∫ ω, F1 ω ∂P := by
    have e1 := integral_sub (iS.div_const (zetaReal L β ^ 2)) iF3
    have e2 : ∫ ω, a * F1 ω ∂P = a * ∫ ω, F1 ω ∂P := integral_const_mul _ _
    have e3 : ∫ ω, F2 ω / zetaReal L β ^ 2 ∂P = (∫ ω, F2 ω ∂P) / zetaReal L β ^ 2 :=
      integral_div _ _
    rw [← e2, ← e3, ← e1]
    exact hint
  have hF2 : ∫ ω, F2 ω ∂P =
      (∫⁻ ω, (bigEvent L β h x).indicator S ω ∂P).toReal := eS'
  rw [← hF2] at eS
  rw [hF3] at hpin
  let c := ξ ^ 6 / (contactMult L β * chiReal L β)
  have hc : 0 < c := by positivity
  have hcval : c / zetaReal L β ^ 2 = 1 / chiReal L β ^ 2 := by
    simp only [c, contactMult, ← hξdef]; field_simp
  have hsD : scaledSigma L β x = c * (a * ∫ ω, F1 ω ∂P) := by
    unfold scaledSigma
    rw [hjoin, hF1]
    simp only [c, a, ← hξdef]; field_simp
  have h5 := mul_le_mul_of_nonneg_left hint' hc.le
  rw [hsD]
  have h6 : c * ((∫ ω, F2 ω ∂P) / zetaReal L β ^ 2) = (∫ ω, F2 ω ∂P) / chiReal L β ^ 2 := by
    rw [mul_div_assoc', mul_comm c, mul_div_assoc, hcval]; ring
  have h7 : c * ∫ ω, F3 ω ∂P ≤ ε := hpin
  have h8 := div_le_div_of_nonneg_right eS (sq_nonneg (chiReal L β))
  rw [mul_div_cancel_left₀ _ (by positivity)] at h8
  rw [mul_sub, h6] at h5
  linarith

/-- The independent smoothing in the coordinates of a pair. -/
theorem gaussSmoothing_eq {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (hξ : 0 < corrLength L β) {d : ℝ}
    (hd : 0 < d) (x : Pt) :
    gaussSmoothing L β d x = ∑' z : Pt × Pt, lat d (corrLength L β) (z.2 - z.1) *
      (normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2)) := by
  have hsm := summable_weighted hs x (lat d (corrLength L β)) _ (lat_nonneg d _)
    (lat_le hd hξ.le)
    (fun z => normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2))
    (fun z => mul_nonneg (normalizedTwoPoint_nonneg L β _) (normalizedTwoPoint_nonneg L β _))
    (fun z => le_rfl)
  rw [hsm.tsum_prod]
  unfold gaussSmoothing
  refine tsum_congr fun u => ?_
  rw [← (Equiv.subLeft x).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.subLeft_apply]
  change _ * _ * lat d (corrLength L β) (x - u - (x - v)) = _
  rw [show x - u - (x - v) = v - u by abel, mul_comm]

end Z6.TwoPoint.Lower
end
