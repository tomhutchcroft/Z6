module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Gauss
public import Z6.TwoPoint.Lower.Core

/-!
# The lower comparison at one intensity
Source: `tp:lower`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Lower

/-- One small side against the Gaussian weight. Source: `tp:lower` (second step). -/
theorem small_side_le {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (hξ : 0 < corrLength L β)
    {d : ℝ} (hd : 0 < d) (hsum : Summable (lat d (corrLength L β)))
    {G : ℝ} (hG : ∑' z, lat d (corrLength L β) z ≤ G * corrLength L β ^ 6)
    (x : Pt) (hρ : Real.sqrt d ≤ rad x / corrLength L β)
    {D : ℝ} (hD : 0 < D) (hm : ∀ u, rad x / 3 ≤ rad u → scaledMu L β u ≤ D)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hw : WeakBound (corrLength L β ^ 6) B (normalizedTwoPoint L β))
    (q : Pt → ℝ) (hq : ∀ z, 0 ≤ q z) (hqμ : ∀ z, q z ≤ normalizedTwoPoint L β z)
    (hqδ : ∑' z, q z ≤ δ) :
    ∑' p : Pt × Pt, lat d (corrLength L β) p.1 *
        (q p.2 * normalizedTwoPoint L β (x - p.1 - p.2)) ≤
      (d ^ 6)⁻¹ * Real.exp (-(1 / (18 * d))) +
        G * (D*δ + (1+B) * D^(3/4 : ℝ) * δ^(1/4 : ℝ)) := by
  set ξ := corrLength L β
  set E := D*δ + (1+B) * D^(3/4 : ℝ) * δ^(1/4 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hξ6 : 0 < ξ ^ 6 := by positivity
  have htail : (∑' z, if rad x / 3 ≤ rad z then normalizedTwoPoint L β z else 0) ≤ 1 := by
    have hμ := hasSum_mu hs
    rw [← hμ.tsum_eq]
    have hle : ∀ z, (if rad x / 3 ≤ rad z then normalizedTwoPoint L β z else 0) ≤
        normalizedTwoPoint L β z := fun z => by
      split_ifs
      · exact le_rfl
      · exact normalizedTwoPoint_nonneg L β z
    refine Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun z => ?_) hle hμ.summable)
      hμ.summable
    split_ifs
    · exact normalizedTwoPoint_nonneg L β z
    · exact le_rfl
  have hconv : ∀ y, 2 * rad x / 3 ≤ rad y → latticeConv q (normalizedTwoPoint L β) y ≤
    E / ξ ^ 6 := by
    intro y hy
    rw [le_div_iff₀ hξ6, mul_comm]
    exact (longLeg (normalizedTwoPoint L β) q (normalizedTwoPoint_nonneg L β) (hasSum_mu hs)
      (fun z => ⟨hq z, hqμ z⟩) (ξ ^ 6) B (rad x) D δ 1 hξ6 hB hD hδ one_pos hw hqδ hm htail
      y hy).1
  have h := (weighted_latticeConv_le (lat d ξ) q (normalizedTwoPoint L β) (lat_nonneg d ξ)
    hsum hq hqμ
    (hasSum_mu hs) x (d ^ 6)⁻¹ ((d ^ 6)⁻¹ * Real.exp (-(1 / (18 * d)))) (E / ξ ^ 6)
    (lat_le hd hξ.le) (by positivity) (by positivity) fun z => ?_).2
  · refine h.trans (add_le_add le_rfl ?_)
    calc E / ξ ^ 6 * ∑' z, lat d ξ z ≤ E / ξ ^ 6 * (G * ξ ^ 6) := by gcongr
      _ = _ := by field_simp
  · rcases le_total (rad x / 3) (rad z) with hz | hz
    · exact Or.inl (lat_far hd hξ hρ z hz)
    · exact Or.inr (hconv _ (rad_sub_ge_two_thirds x z rfl hz))

/-- Source: `tp:lower`, with all errors explicit. -/
theorem lower_fixed {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (hG0 : 0 < flowG L β)
    (hξ : 0 < corrLength L β)
    {d : ℝ} (hd : 0 < d) (hsum : Summable (lat d (corrLength L β)))
    {G : ℝ} (hG : ∑' z, lat d (corrLength L β) z ≤ G * corrLength L β ^ 6)
    (x : Pt) (hx : 0 < rad x) (hρ : Real.sqrt d ≤ rad x / corrLength L β)
    {D : ℝ} (hD : 0 < D) (hm : ∀ u, rad x / 3 ≤ rad u → scaledMu L β u ≤ D)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hw : WeakBound (corrLength L β ^ 6) B (normalizedTwoPoint L β))
    {h ε N : ℝ} (hN : 0 < N) (hmult : N ≤ contactMult L β)
    (hvol : volumeBiased L β (fun A => if normalizedVolume L β A < h then 1 else 0) ≤
      ENNReal.ofReal δ)
    (hjoin : sigmaLaw L β x = pinnedMean L β x (contact L) / (flowG L β * chiReal L β ^ 2))
    (hpin : corrLength L β ^ 6 / (contactMult L β * chiReal L β) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then
          |rescaledContact L β A B - approxContact L β d A B| else 0) ≤ ε) :
    gaussSmoothing L β d x - ((d ^ 6)⁻¹ * (d ^ 8 / 2 + (d ^ 16)⁻¹ * (D / N)) +
      2 * ((d ^ 6)⁻¹ * Real.exp (-(1 / (18 * d))) +
        G * (D*δ + (1+B) * D^(3/4 : ℝ) * δ^(1/4 : ℝ))) + ε) ≤ scaledSigma L β x := by
  have hχ := chiReal_pos (ofReal_lt_critical hs)
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (ofReal_lt_critical hs))
  have hge := scaledSigma_ge hs hG0 hξ hd hsum h ε x hjoin hpin
  have hp1 := tsum_smallLaw_le hs h δ hδ.le hvol
  have s1 := small_side_le hs hξ hd hsum hG x hρ hD hm hB hδ hw (smallLaw L β h)
    (smallLaw_nonneg L β h) (smallLaw_le L β h) hp1
  have s2 := small_side_le hs hξ hd hsum hG x hρ hD hm hB hδ hw
    (fun z => smallLaw L β h (-z)) (fun z => smallLaw_nonneg L β h _)
    (fun z => by rw [← normalizedTwoPoint_neg L β z]; exact smallLaw_le L β h _)
    (((Equiv.neg Pt).tsum_eq (smallLaw L β h)).trans_le hp1)
  rw [← tsum_left (lat d (corrLength L β)) (smallLaw L β h) (normalizedTwoPoint L β) x] at s1
  rw [← tsum_right (lat d (corrLength L β)) (smallLaw L β h) (normalizedTwoPoint L β) x] at s2
  -- the total loss
  have hloss : gaussSmoothing L β d x -
      (∑' z : Pt × Pt, lat d (corrLength L β) (z.2 - z.1) *
        ((percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2)) ≤
      (d ^ 6)⁻¹ * (d ^ 8 / 2 + (d ^ 16)⁻¹ * (D / N)) := by
    have i1 := summable_weighted hs x (lat d (corrLength L β)) _ (lat_nonneg d _)
      (lat_le hd hξ.le)
      (fun z => normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2))
      (fun z => mul_nonneg (normalizedTwoPoint_nonneg L β _) (normalizedTwoPoint_nonneg L β _))
      (fun z => le_rfl)
    have i2 := summable_weighted hs x (lat d (corrLength L β)) _ (lat_nonneg d _)
      (lat_le hd hξ.le)
      (fun z => (percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2)
      (fun z => by positivity) (fun z => pairEvent_real_le L β x z.1 z.2)
    rw [gaussSmoothing_eq hs hξ hd x, ← i1.tsum_sub i2]
    have hY := tsum_pairLoss_le hs x (Y := (d ^ 8)⁻¹) (by positivity)
    have hle : ∀ z : Pt × Pt, lat d (corrLength L β) (z.2 - z.1) *
          (normalizedTwoPoint L β z.1 * normalizedTwoPoint L β (x - z.2)) -
        lat d (corrLength L β) (z.2 - z.1) *
          ((percolationMeasure L β (pairEvent x z.1 z.2)).toReal / chiReal L β ^ 2) ≤
        (d ^ 6)⁻¹ * pairLoss L β x z := fun z => by
      rw [← mul_sub, ← pairLoss_eq]
      exact mul_le_mul_of_nonneg_right (lat_le hd hξ.le _) (pairLoss_nonneg L β x z)
    refine ((i1.sub i2).tsum_le_tsum hle ((summable_pairLoss hs x).mul_left _)).trans ?_
    rw [tsum_mul_left]
    gcongr
    refine hY.trans (add_le_add (le_of_eq (by field_simp)) ?_)
    have hmx : scaledMu L β x ≤ D := hm x (by linarith)
    have e : (zetaReal L β / chiReal L β) ^ 2 * tau L β x = scaledMu L β x / contactMult L β := by
      unfold scaledMu contactMult normalizedTwoPoint tau
      field_simp
    have hm0 : 0 ≤ scaledMu L β x :=
      mul_nonneg (by positivity) (normalizedTwoPoint_nonneg L β x)
    calc ((d ^ 8)⁻¹) ^ 2 * (zetaReal L β / chiReal L β) ^ 2 * tau L β x
        = (d ^ 16)⁻¹ * (scaledMu L β x / contactMult L β) := by
          rw [mul_assoc, e, inv_pow, ← pow_mul]
      _ ≤ _ := by gcongr
  linarith

end Z6.TwoPoint.Lower
end
