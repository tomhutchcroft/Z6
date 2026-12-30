module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Lower.Pairs
public import Z6.External.Harris
public import Z6.Combinatorics.PivotalMonotone

/-!
# Harris for two capped sizes
Source: `tp:loss`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Lower

/-- The size of the cluster of `x`, capped at `R`. -/
def capSize (R : ℝ≥0) (x : Pt) (ω : Config) : ℝ≥0∞ :=
  min ((cluster ω x).encard : ℝ≥0∞) R

theorem capSize_le (R : ℝ≥0) (x : Pt) (ω : Config) : capSize R x ω ≤ R := min_le_right _ _

theorem capSize_ne_top (R : ℝ≥0) (x : Pt) (ω : Config) : capSize R x ω ≠ ⊤ :=
  ((capSize_le R x ω).trans_lt ENNReal.coe_lt_top).ne

theorem measurable_capSize (R : ℝ≥0) (x : Pt) : Measurable (capSize R x) :=
  (measurable_encard_cluster x).min measurable_const

theorem capSize_mono (R : ℝ≥0) (x : Pt) : Monotone (capSize R x) := fun _ _ h =>
  min_le_min (ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono h x))) le_rfl

theorem lintegral_capSize (L : ℕ) (β : ℝ≥0) (R : ℝ≥0) (x : Pt) :
    ∫⁻ ω, capSize R x ω ∂percolationMeasure L β =
      ∫⁻ ω, capSize R 0 ω ∂percolationMeasure L β := by
  have h := lintegral_cluster_at L β x (fun A => min (A.encard : ℝ≥0∞) R)
  simp only [(add_left_injective x).encard_image] at h
  exact h

/-- Harris for the two capped sizes. -/
theorem capSize_harris (L : ℕ) (β : ℝ≥0) (R : ℝ≥0) (x : Pt) :
    (∫⁻ ω, capSize R 0 ω ∂percolationMeasure L β) ^ 2 ≤
      ∫⁻ ω, capSize R 0 ω * capSize R x ω ∂percolationMeasure L β := by
  set P := percolationMeasure L β
  have hr : ∀ y ω, (capSize R y ω).toReal ≤ R := fun y ω =>
    ENNReal.toReal_le_coe_of_le_coe (capSize_le R y ω)
  have hm : ∀ y, Measurable fun ω => (capSize R y ω).toReal := fun y =>
    (measurable_capSize R y).ennreal_toReal
  have hmono : ∀ y, Monotone fun ω => (capSize R y ω).toReal := fun y _ _ h =>
    ENNReal.toReal_mono (capSize_ne_top R y _) (capSize_mono R y h)
  have hL : ∀ y, MemLp (fun ω => (capSize R y ω).toReal) 2 P := fun y =>
    MemLp.of_bound (hm y).aestronglyMeasurable R (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hr y ω)
  have h := percolationMeasure_harris L β (hmono 0) (hmono x) (hm 0) (hm x) (hL 0) (hL x)
  have e : ∀ y, ∫ ω, (capSize R y ω).toReal ∂P = (∫⁻ ω, capSize R 0 ω ∂P).toReal := fun y => by
    rw [integral_toReal (measurable_capSize R y).aemeasurable
      (ae_of_all _ fun ω => (capSize_ne_top R y ω).lt_top), lintegral_capSize]
  have e2 : ∫ ω, (capSize R 0 ω).toReal * (capSize R x ω).toReal ∂P =
      (∫⁻ ω, capSize R 0 ω * capSize R x ω ∂P).toReal := by
    simp_rw [← ENNReal.toReal_mul]
    exact integral_toReal ((measurable_capSize R 0).mul (measurable_capSize R x)).aemeasurable
      (ae_of_all _ fun ω => ENNReal.mul_lt_top (capSize_ne_top R 0 ω).lt_top
        (capSize_ne_top R x ω).lt_top)
  have f1 : ∫⁻ ω, capSize R 0 ω ∂P ≠ ⊤ := by
    refine ((lintegral_mono fun ω => capSize_le R 0 ω).trans_lt ?_).ne
    simp [ENNReal.coe_lt_top]
  have f2 : ∫⁻ ω, capSize R 0 ω * capSize R x ω ∂P ≠ ⊤ := by
    refine ((lintegral_mono fun ω =>
      mul_le_mul' (capSize_le R 0 ω) (capSize_le R x ω)).trans_lt ?_).ne
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.coe_mul]
    exact ENNReal.coe_lt_top
  change (∫ ω, (capSize R 0 ω).toReal ∂P) * (∫ ω, (capSize R x ω).toReal ∂P) ≤ _ at h
  rw [e 0, e x, e2, ← ENNReal.toReal_mul, ← pow_two] at h
  exact (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top f1) f2).1 h

/-- Splitting on the common cluster. -/
theorem capSize_product_le (L : ℕ) (β : ℝ≥0) (R : ℝ≥0) (x : Pt) :
    ∫⁻ ω, capSize R 0 ω * capSize R x ω ∂percolationMeasure L β ≤
      (∑' z : Pt × Pt, percolationMeasure L β (pairEvent x z.1 z.2)) +
        (R : ℝ≥0∞) ^ 2 * twoPoint L β x := by
  classical
  rw [tsum_pairEvent, twoPoint,
    ← lintegral_indicator_const (measurableSet_connected 0 x),
    ← lintegral_add_right _ (measurable_const.indicator (measurableSet_connected 0 x))]
  refine lintegral_mono fun ω => ?_
  by_cases h : x ∈ cluster ω 0
  · have h1 : ω ∈ {ω : Config | x ∈ cluster ω 0} := h
    rw [Set.indicator_of_mem h1, pow_two]
    exact (mul_le_mul' (capSize_le R 0 ω) (capSize_le R x ω)).trans le_add_self
  · have h1 : ω ∈ {ω : Config | cluster ω 0 ≠ cluster ω x} := (cluster_ne_iff ω 0 x).2 h
    rw [Set.indicator_of_mem h1]
    exact (mul_le_mul' (min_le_left _ _) (min_le_left _ _)).trans le_self_add

/-- The loss from the cap. -/
theorem chi_le_cap {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (R : ℝ≥0) (hR : 0 < R) :
    chiReal L β ≤ (∫⁻ ω, capSize R 0 ω ∂percolationMeasure L β).toReal +
      chiReal L β * zetaReal L β / (4 * R) := by
  have hR' : (0 : ℝ) < R := hR
  have h4 : (0 : ℝ) ≤ 1 / (4 * R) := by positivity
  have hpt : ∀ ω : Config, ((cluster ω 0).encard : ℝ≥0∞) ≤
      capSize R 0 ω + ENNReal.ofReal (1 / (4 * R)) * ((cluster ω 0).encard : ℝ≥0∞) ^ 2 := by
    intro ω
    unfold capSize
    generalize ((cluster ω 0).encard : ℝ≥0∞) = n
    rcases eq_or_ne n ⊤ with rfl | hn
    · have : ENNReal.ofReal (1 / (4 * R)) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [ENNReal.top_pow two_ne_zero, ENNReal.mul_top this]
      exact le_top.trans le_add_self
    · lift n to ℝ≥0 using hn
      rw [ENNReal.ofReal, ← ENNReal.coe_min, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
        ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ h4]
      have hsq : (n : ℝ) - R ≤ 1 / (4 * R) * n ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) - 2 * R)]
      have h0 : 0 ≤ 1 / (4 * (R : ℝ)) * (n : ℝ) ^ 2 := by positivity
      rcases min_cases (n : ℝ) (R : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have h := lintegral_mono (μ := percolationMeasure L β) hpt
  rw [lintegral_add_left (measurable_capSize R 0), lintegral_const_mul _
    ((measurable_encard_cluster 0).pow_const 2)] at h
  change susceptibility L β ≤ _ + _ * volumeSecondMoment L β at h
  have f1 : ∫⁻ ω, capSize R 0 ω ∂percolationMeasure L β ≠ ⊤ := by
    refine ((lintegral_mono fun ω => capSize_le R 0 ω).trans_lt ?_).ne
    simp [ENNReal.coe_lt_top]
  have f2 : ENNReal.ofReal (1 / (4 * R)) * volumeSecondMoment L β ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volumeSecondMoment_lt_top hs).ne
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩) h
  rw [ENNReal.toReal_add f1 f2, ENNReal.toReal_mul, ENNReal.toReal_ofReal h4,
    volumeSecondMoment_toReal_eq hs, ← chiReal_coe] at h'
  calc _ ≤ _ := h'
    _ = _ := by ring

theorem cap_le_chi {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (R : ℝ≥0) :
    (∫⁻ ω, capSize R 0 ω ∂percolationMeasure L β).toReal ≤ chiReal L β := by
  rw [chiReal_coe]
  exact ENNReal.toReal_mono (susceptibility_lt_top hs).ne
    (lintegral_mono fun ω => min_le_left _ _)

theorem hasSum_mu_sub {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) :
    HasSum (fun v => normalizedTwoPoint L β (x - v)) 1 :=
  (Equiv.subLeft x).hasSum_iff.2 (hasSum_mu hs)

theorem hasSum_mu_prod {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) :
    HasSum (fun z : Pt × Pt => normalizedTwoPoint L β z.1 *
      normalizedTwoPoint L β (x - z.2)) 1 := by
  have h1 := hasSum_mu hs
  have h2 := hasSum_mu_sub hs x
  have h := h1.mul h2 (h1.summable.mul_of_nonneg h2.summable
    (fun u => normalizedTwoPoint_nonneg L β u) (fun u => normalizedTwoPoint_nonneg L β _))
  simpa using h

theorem pairEvent_real_le (L : ℕ) (β : ℝ≥0) (x u v : Pt) :
    (percolationMeasure L β (pairEvent x u v)).toReal / chiReal L β ^ 2 ≤
      normalizedTwoPoint L β u * normalizedTwoPoint L β (x - v) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (twoPoint_ne_top L β u)
    (twoPoint_ne_top L β (x - v))) (pairEvent_le L β x u v)
  rw [ENNReal.toReal_mul] at h
  calc _ ≤ (twoPoint L β u).toReal * (twoPoint L β (x - v)).toReal / chiReal L β ^ 2 := by gcongr
    _ = _ := by simp only [normalizedTwoPoint]; ring

theorem pairLoss_eq (L : ℕ) (β : ℝ≥0) (x : Pt) (z : Pt × Pt) :
    pairLoss L β x z = normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2) -
      (percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2 := rfl

theorem pairLoss_nonneg (L : ℕ) (β : ℝ≥0) (x : Pt) (z : Pt × Pt) : 0 ≤ pairLoss L β x z := by
  rw [pairLoss_eq]
  exact sub_nonneg.2 (pairEvent_real_le L β x z.1 z.2)

theorem summable_pairEvent {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) :
    Summable fun z : Pt × Pt =>
      (percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun z => pairEvent_real_le L β x z.1 z.2) (hasSum_mu_prod hs x).summable

theorem summable_pairLoss {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) :
    Summable (pairLoss L β x) :=
  (hasSum_mu_prod hs x).summable.sub (summable_pairEvent hs x)

/-- Source: `tp:loss`, `eq:tp-loss`. -/
theorem tsum_pairLoss_le {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (x : Pt) {Y : ℝ} (hY : 0 < Y) :
    (∑' z, pairLoss L β x z) ≤
      1 / (2 * Y) + Y^2 * (zetaReal L β / chiReal L β)^2 * tau L β x := by
  have hs' := ofReal_lt_critical hs
  have hχ : 0 < chiReal L β := chiReal_pos hs'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hs')
  have hsum : Summable fun z : Pt × Pt =>
      (percolationMeasure L β (pairEvent x z.1 z.2)).toReal := by
    have := (summable_pairEvent hs x).mul_right (chiReal L β ^ 2)
    refine this.congr fun z => ?_
    field_simp
  set T := ∑' z : Pt × Pt, (percolationMeasure L β (pairEvent x z.1 z.2)).toReal with hT
  have e1 : (∑' z, pairLoss L β x z) = 1 - T / chiReal L β ^ 2 := by
    simp only [pairLoss_eq]
    rw [(hasSum_mu_prod hs x).summable.tsum_sub (summable_pairEvent hs x),
      (hasSum_mu_prod hs x).tsum_eq, tsum_div_const]
  have hTtop : (∑' z : Pt × Pt, percolationMeasure L β (pairEvent x z.1 z.2)) =
      ENNReal.ofReal T := by
    rw [hT, ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
    exact tsum_congr fun z => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hT0 : 0 ≤ T := tsum_nonneg fun _ => ENNReal.toReal_nonneg
  let R : ℝ≥0 := ⟨Y * zetaReal L β, by positivity⟩
  have hR : (R : ℝ) = Y * zetaReal L β := rfl
  have hR0 : 0 < R := by
    rw [← NNReal.coe_pos, hR]; positivity
  set a := (∫⁻ ω, capSize R 0 ω ∂percolationMeasure L β).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have h1 : a ^ 2 ≤ T + (R : ℝ) ^ 2 * tau L β x := by
    have h := (capSize_harris L β R x).trans (capSize_product_le L β R x)
    rw [hTtop] at h
    have hf : (R : ℝ≥0∞) ^ 2 * twoPoint L β x ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (twoPoint_ne_top L β x)
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hf⟩) h
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hT0,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have h2 := chi_le_cap hs R hR0
  have h3 := cap_le_chi hs R
  rw [← ha] at h2 h3
  have h4 : chiReal L β * zetaReal L β / (4 * R) = chiReal L β / (4 * Y) := by
    rw [hR]; field_simp
  rw [h4] at h2
  have h5 : chiReal L β ^ 2 - a ^ 2 ≤ chiReal L β ^ 2 / (2 * Y) := by
    have : chiReal L β ^ 2 / (2 * Y) = 2 * chiReal L β * (chiReal L β / (4 * Y)) := by
      field_simp; ring
    rw [this]
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3)]
  rw [e1]
  have h6 : chiReal L β ^ 2 - T ≤
      chiReal L β ^ 2 / (2 * Y) + (Y * zetaReal L β) ^ 2 * tau L β x := by
    rw [hR] at h1; linarith
  calc 1 - T / chiReal L β ^ 2 = (chiReal L β ^ 2 - T) / chiReal L β ^ 2 := by field_simp
    _ ≤ (chiReal L β ^ 2 / (2 * Y) + (Y * zetaReal L β) ^ 2 * tau L β x) / chiReal L β ^ 2 := by
        gcongr
    _ = _ := by field_simp

end Z6.TwoPoint.Lower
end
