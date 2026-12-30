module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Clock thinning: the past log-time window

Conditional on the three listed inputs, the thinned intensity lies inside the known past window.
The helper lemmas compare the flow variables on the window by mean-value secants in the log-time.
-/

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

public section

namespace Z6

namespace Auxiliary643

private theorem secant {L : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (ht : flowTime L a ≤ flowTime L b) {f r : ℝ → ℝ} {lo hi : ℝ}
    (hclock : ∀ x ∈ Set.Icc a b, derivWithin (flowTime L) (Set.Ici 0) x ≠ 0)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f
      (r x * derivWithin (flowTime L) (Set.Ici 0) x) x)
    (hr : ∀ x ∈ Set.Icc a b, lo ≤ r x ∧ r x ≤ hi) :
    (flowTime L b - flowTime L a) * lo ≤ f b - f a ∧
      f b - f a ≤ (flowTime L b - flowTime L a) * hi := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have htt (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (flowTime L) (derivWithin (flowTime L) (Set.Ici 0) x) x :=
    (differentiableWithinAt_of_derivWithin_ne_zero (hclock x hx)).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (ha.trans_le hx.1))
  obtain ⟨x, hx, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun x => r x * derivWithin (flowTime L) (Set.Ici 0) x) hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Set.Ioo_subset_Icc_self hx))
    (flowTime L) (fun x => derivWithin (flowTime L) (Set.Ici 0) x)
    (fun x hx => (htt x hx).continuousAt.continuousWithinAt)
    (fun x hx => htt x (Set.Ioo_subset_Icc_self hx))
  have hx' := Set.Ioo_subset_Icc_self hx
  rw [← mul_assoc] at h
  have h2 : f b - f a = (flowTime L b - flowTime L a) * r x :=
    (mul_right_cancel₀ (hclock x hx') h).symm
  have hd : 0 ≤ flowTime L b - flowTime L a := sub_nonneg.mpr ht
  rw [h2]
  exact ⟨mul_le_mul_of_nonneg_left (hr x hx').1 hd, mul_le_mul_of_nonneg_left (hr x hx').2 hd⟩

private theorem hasDerivAt_of_timeDeriv {L : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (h : timeDeriv L f x ≠ 0) :
    derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 ∧
      HasDerivAt f (timeDeriv L f x * derivWithin (flowTime L) (Set.Ici 0) x) x := by
  have hf : derivWithin f (Set.Ici 0) x ≠ 0 := fun hz => h (by simp [timeDeriv, hz])
  have ht : derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 := fun hz =>
    h (by simp [timeDeriv, hz])
  refine ⟨ht, ?_⟩
  rw [timeDeriv, div_mul_cancel₀ _ ht]
  exact (differentiableWithinAt_of_derivWithin_ne_zero hf).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hx)

private theorem hasDeriv_inv_lambda {L : ℕ} {δ : ℝ} (hδ : δ ≤ 1e-5) {x : ℝ} (hx : 0 < x)
    (hlam : 0 < flowLambda L x)
    (h : |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ) :
    derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 ∧
      HasDerivAt (fun y => (flowLambda L y)⁻¹)
        (-(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2) *
          derivWithin (flowTime L) (Set.Ici 0) x) x := by
  have hlt : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 < 0 := by
    have := (abs_le.mp h).2
    norm_num at hδ
    linarith only [this, hδ]
  have hne : timeDeriv L (flowLambda L) x ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨ht, hd⟩ := hasDerivAt_of_timeDeriv (L := L) hx hne
  refine ⟨ht, ?_⟩
  have := hd.inv hlam.ne'
  convert this using 1
  field_simp

private theorem hasDeriv_log_G {L : ℕ} {δ : ℝ} (hδ : δ ≤ 1e-5) {x : ℝ} (hx : 0 < x)
    (hlam : 0 < flowLambda L x)
    (h : |gRate L x / flowLambda L x + 3| ≤ δ) :
    derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 ∧
      HasDerivAt (fun b => Real.log (flowG L b))
        (gRate L x * derivWithin (flowTime L) (Set.Ici 0) x) x ∧
      |gRate L x| ≤ 4 * flowLambda L x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  norm_num at hδ
  have hlt : gRate L x / flowLambda L x < 0 := by linarith only [hhi, hδ]
  have hne : gRate L x ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨ht, hd⟩ := hasDerivAt_of_timeDeriv (L := L) (f := fun b => Real.log (flowG L b)) hx hne
  refine ⟨ht, hd, ?_⟩
  have h1 : gRate L x / flowLambda L x ≥ -4 := by linarith only [hlo, hδ]
  rw [abs_of_neg (by simpa [div_neg_iff, hlam.not_gt] using hlt : gRate L x < 0 ∧ 0 < flowLambda L x).1]
  have := (le_div_iff₀ hlam).mp h1
  linarith only [this]

private theorem inv_lambda_secant {L : ℕ} {δ M T : ℝ}
    (hPB : ProvisionalBounds L δ M (entryS0 L / 2) T) (hL : 1 ≤ L)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hsa : entryS0 L / 2 ≤ flowTime L a) (hbT : flowTime L b ≤ T) :
    (flowTime L b - flowTime L a) * (21 / 2 - δ) ≤
        (flowLambda L b)⁻¹ - (flowLambda L a)⁻¹ ∧
      (flowLambda L b)⁻¹ - (flowLambda L a)⁻¹ ≤ (flowTime L b - flowTime L a) * (21 / 2 + δ) := by
  have key : ∀ x ∈ Set.Icc a b, 0 < x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      entryS0 L / 2 ≤ flowTime L x ∧ flowTime L x ≤ T := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    exact ⟨hx0, hxc, hsa.trans (Auxiliary269.flowTime_mono_real ha.le hx.1 hxc),
      (Auxiliary269.flowTime_mono_real hx0.le hx.2 hb).trans hbT⟩
  have hdel := hPB.2.1
  have hmain : ∀ x ∈ Set.Icc a b,
      derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 ∧
        HasDerivAt (fun y => (flowLambda L y)⁻¹)
          (-(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2) *
            derivWithin (flowTime L) (Set.Ici 0) x) x ∧
        21 / 2 - δ ≤ -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2) ∧
        -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2) ≤ 21 / 2 + δ := by
    intro x hx
    obtain ⟨hx0, hxc, h1, h2⟩ := key x hx
    have hlam := flowLambda_pos hL hx0 hxc
    have hrate := (hPB.2.2.2 x hx0.le hxc h1 h2).2.2.1
    obtain ⟨c1, c2⟩ := hasDeriv_inv_lambda (L := L) hdel hx0 hlam hrate
    obtain ⟨hlo, hhi⟩ := abs_le.mp hrate
    exact ⟨c1, c2, by linarith only [hhi], by linarith only [hlo]⟩
  exact secant (f := fun y => (flowLambda L y)⁻¹)
    (r := fun x => -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2)) hab ha
    (Auxiliary269.flowTime_mono_real ha.le hab hb)
    (fun x hx => (hmain x hx).1) (fun x hx => (hmain x hx).2.1)
    (fun x hx => ⟨(hmain x hx).2.2.1, (hmain x hx).2.2.2⟩)

private theorem log_G_secant {L : ℕ} {δ M T : ℝ}
    (hPB : ProvisionalBounds L δ M (entryS0 L / 2) T) (hL : 1 ≤ L)
    {a b K : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hsa : entryS0 L / 2 ≤ flowTime L a) (hbT : flowTime L b ≤ T)
    (hK : ∀ x ∈ Set.Icc a b, flowLambda L x ≤ K) :
    |Real.log (flowG L a) - Real.log (flowG L b)| ≤ 4 * K * (flowTime L b - flowTime L a) := by
  have key : ∀ x ∈ Set.Icc a b, 0 < x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      entryS0 L / 2 ≤ flowTime L x ∧ flowTime L x ≤ T := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    exact ⟨hx0, hxc, hsa.trans (Auxiliary269.flowTime_mono_real ha.le hx.1 hxc),
      (Auxiliary269.flowTime_mono_real hx0.le hx.2 hb).trans hbT⟩
  have hdel := hPB.2.1
  have hmain : ∀ x ∈ Set.Icc a b,
      derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 ∧
        HasDerivAt (fun y => Real.log (flowG L y))
          (gRate L x * derivWithin (flowTime L) (Set.Ici 0) x) x ∧
        -(4 * K) ≤ gRate L x ∧ gRate L x ≤ 4 * K := by
    intro x hx
    obtain ⟨hx0, hxc, h1, h2⟩ := key x hx
    have hlam := flowLambda_pos hL hx0 hxc
    have hrate := (hPB.2.2.2 x hx0.le hxc h1 h2).1
    obtain ⟨c1, c2, c3⟩ := hasDeriv_log_G (L := L) hdel hx0 hlam hrate
    obtain ⟨c4, c5⟩ := abs_le.mp c3
    have := hK x hx
    exact ⟨c1, c2, by linarith only [c4, this], by linarith only [c5, this]⟩
  obtain ⟨h1, h2⟩ := secant (f := fun y => Real.log (flowG L y)) (r := fun x => gRate L x)
    hab ha (Auxiliary269.flowTime_mono_real ha.le hab hb)
    (fun x hx => (hmain x hx).1) (fun x hx => (hmain x hx).2.1)
    (fun x hx => ⟨(hmain x hx).2.2.1, (hmain x hx).2.2.2⟩)
  have hd : 0 ≤ flowTime L b - flowTime L a := sub_nonneg.mpr (Auxiliary269.flowTime_mono_real ha.le hab hb)
  rw [abs_le]
  constructor <;> nlinarith only [h1, h2, hd]

private theorem flowG_pos_real {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hxc : ENNReal.ofReal x < criticalIntensity L) : 0 < flowG L x := by
  have := Auxiliary243.flowG_pos hL (β := x.toNNReal) hxc
  rwa [Real.coe_toNNReal _ hx.le] at this

private theorem hasDerivAt_flowTime {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hxc : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
  have hne : derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 := by
    rw [derivWithin_flowTime hx.le hxc]
    exact (mul_pos (flowG_pos_real hL hx hxc) (chiReal_pos hxc)).ne'
  have := (differentiableWithinAt_of_derivWithin_ne_zero hne).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hx)
  rwa [derivWithin_flowTime hx.le hxc] at this

private theorem continuousOn_flowTime {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 < a)
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    ContinuousOn (flowTime L) (Set.Icc a b) := by
  intro x hx
  have hx0 : 0 < x := ha.trans_le hx.1
  have hxc : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  exact (hasDerivAt_flowTime hL hx0 hxc).continuousAt.continuousWithinAt

private theorem window_compare {L : ℕ} {δ M T : ℝ}
    (hPB : ProvisionalBounds L δ M (entryS0 L / 2) T) (hL : 1 ≤ L)
    {βs β : ℝ} (hsb : βs ≤ β) (hβs0 : 0 < βs) (hβ : ENNReal.ofReal β < criticalIntensity L)
    (hsa : entryS0 L / 2 ≤ flowTime L βs) (hβT : flowTime L β ≤ T)
    (hW1 : 22 * flowLambda L β * (flowTime L β - flowTime L βs) ≤ 1)
    (hW2 : 8 * flowLambda L β * (flowTime L β - flowTime L βs) ≤ 1 / 2) :
    ∀ x ∈ Set.Icc βs β, flowLambda L x ≤ 2 * flowLambda L β ∧
      flowG L x ≤ 2 * flowG L β := by
  have hδ := hPB.2.1
  have hδ0 := hPB.1
  have hβ0 : 0 < β := hβs0.trans_le hsb
  have hlβ : 0 < flowLambda L β := flowLambda_pos hL hβ0 hβ
  have hxc : ∀ x ∈ Set.Icc βs β, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ
  have hlam : ∀ x ∈ Set.Icc βs β, flowLambda L x ≤ 2 * flowLambda L β := by
    intro x hx
    have hx0 : 0 < x := hβs0.trans_le hx.1
    have hlx : 0 < flowLambda L x := flowLambda_pos hL hx0 (hxc x hx)
    have hsx : entryS0 L / 2 ≤ flowTime L x :=
      hsa.trans (Auxiliary269.flowTime_mono_real hβs0.le hx.1 (hxc x hx))
    have hxt : flowTime L βs ≤ flowTime L x := Auxiliary269.flowTime_mono_real hβs0.le hx.1 (hxc x hx)
    obtain ⟨-, h2⟩ := inv_lambda_secant hPB hL hx.2 hx0 hβ hsx hβT
    have hd : 0 ≤ flowTime L β - flowTime L x :=
      sub_nonneg.mpr (Auxiliary269.flowTime_mono_real hx0.le hx.2 hβ)
    norm_num at hδ
    have h3 : (flowLambda L β)⁻¹ - (flowLambda L x)⁻¹ ≤ 11 * (flowTime L β - flowTime L βs) := by
      have : (flowTime L β - flowTime L x) * (21 / 2 + δ) ≤
          11 * (flowTime L β - flowTime L βs) := by
        nlinarith only [hd, hxt, hδ, hδ0]
      linarith only [h2, this]
    have h5 : 11 * (flowTime L β - flowTime L βs) ≤ 2⁻¹ * (flowLambda L β)⁻¹ := by
      have e : 2⁻¹ * (flowLambda L β)⁻¹ - 11 * (flowTime L β - flowTime L βs) =
          (1 - 22 * flowLambda L β * (flowTime L β - flowTime L βs)) /
            (2 * flowLambda L β) := by
        field_simp
        ring
      have : 0 ≤ (1 - 22 * flowLambda L β * (flowTime L β - flowTime L βs)) /
            (2 * flowLambda L β) := div_nonneg (by linarith only [hW1]) (by positivity)
      linarith only [e, this]
    have h4 : (2 * flowLambda L β)⁻¹ ≤ (flowLambda L x)⁻¹ := by
      rw [mul_inv]
      linarith only [h3, h5]
    exact (inv_le_inv₀ (mul_pos two_pos hlβ) hlx).mp h4
  intro x hx
  refine ⟨hlam x hx, ?_⟩
  have hx0 : 0 < x := hβs0.trans_le hx.1
  have hsx : entryS0 L / 2 ≤ flowTime L x :=
    hsa.trans (Auxiliary269.flowTime_mono_real hβs0.le hx.1 (hxc x hx))
  have hxt : flowTime L βs ≤ flowTime L x := Auxiliary269.flowTime_mono_real hβs0.le hx.1 (hxc x hx)
  have hsec := log_G_secant hPB hL (K := 2 * flowLambda L β) hx.2 hx0 hβ hsx hβT
    (fun y hy => hlam y ⟨hx.1.trans hy.1, hy.2⟩)
  have hGx := flowG_pos_real hL hx0 (hxc x hx)
  have hGβ := flowG_pos_real hL hβ0 hβ
  have h6 : 4 * (2 * flowLambda L β) * (flowTime L β - flowTime L x) ≤
      4 * (2 * flowLambda L β) * (flowTime L β - flowTime L βs) :=
    mul_le_mul_of_nonneg_left (by linarith only [hxt]) (by positivity)
  have h7 : Real.log (flowG L x) ≤ Real.log (2 * flowG L β) := by
    rw [Real.log_mul two_ne_zero hGβ.ne']
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num at this
      linarith only [this]
    have h8 := (abs_le.mp hsec).2
    have h9 : 4 * (2 * flowLambda L β) * (flowTime L β - flowTime L βs) =
        8 * flowLambda L β * (flowTime L β - flowTime L βs) := by ring
    linarith only [hl2, h8, h6, hW2, h9]
  exact (Real.log_le_log_iff hGx (mul_pos two_pos hGβ)).mp h7

private theorem beta_gap {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ} (hsb : βs ≤ β) (hβs0 : 0 < βs)
    (hβ : ENNReal.ofReal β < criticalIntensity L)
    (hG : ∀ x ∈ Set.Icc βs β, flowG L x ≤ 2 * flowG L β) :
    Real.exp (-flowTime L βs) - Real.exp (-flowTime L β) ≤
      2 * flowG L β * (β - βs) := by
  have hβ0 : 0 < β := hβs0.trans_le hsb
  have hGβ := flowG_pos_real hL hβ0 hβ
  have hxc : ∀ x ∈ Set.Icc βs β, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ
  let φ : ℝ → ℝ := fun x => x + Real.exp (-flowTime L x) / (2 * flowG L β)
  have hd : ∀ x ∈ Set.Icc βs β,
      HasDerivAt φ (1 - flowG L x / (2 * flowG L β)) x := by
    intro x hx
    have hx0 : 0 < x := hβs0.trans_le hx.1
    have h1 := hasDerivAt_flowTime hL hx0 (hxc x hx)
    have h2 := ((h1.neg).exp).div_const (2 * flowG L β)
    have h3 := (hasDerivAt_id x).add h2
    have h3' : HasDerivAt φ
        (1 + Real.exp ((-flowTime L) x) * -(flowG L x * chiReal L x) / (2 * flowG L β)) x := h3
    refine h3'.congr_deriv ?_
    have hχ := chiReal_pos (hxc x hx)
    have hexp : Real.exp (-flowTime L x) = (chiReal L x)⁻¹ := by
      rw [Real.exp_neg, exp_flowTime (hxc x hx)]
    rw [Pi.neg_apply, hexp]
    field_simp
    ring
  have hmono : MonotoneOn φ (Set.Icc βs β) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc βs β)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      have := hG x hx'
      have h2 : flowG L x / (2 * flowG L β) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith only [this]
      linarith only [h2]
  have := hmono ⟨le_refl _, hsb⟩ ⟨hsb, le_refl _⟩ hsb
  simp only [φ] at this
  have h4 : (Real.exp (-flowTime L βs) - Real.exp (-flowTime L β)) / (2 * flowG L β) ≤
      β - βs := by
    rw [sub_div]
    linarith only [this]
  rw [div_le_iff₀ (by positivity)] at h4
  linarith only [h4]

private theorem le_rangeCount (L : ℕ) : L ≤ rangeCount L := by
  unfold rangeCount
  have : 2 * L + 1 ≤ (2 * L + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  omega

private theorem two_le_entryS0 {L : ℕ} (hL : 1 ≤ L) : 2 ≤ entryS0 L := by
  have h1 : 3 ^ 6 ≤ (2 * L + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 2 ≤ rangeCount L := by unfold rangeCount; omega
  have h3 : (2 : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast h2
  have h4 : entryJ L = ((rangeCount L : ℕ) : ℝ)⁻¹ := rfl
  have h5 : Real.log 2 ≤ Real.log (rangeCount L) := Real.log_le_log (by norm_num) h3
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith only [this]
  have h6 : entryR L = 1 + Real.log (rangeCount L) := by
    rw [entryR, h4, inv_inv]
  rw [entryS0, h6]
  nlinarith only [h5, hl2]

private theorem rpow_nine_tenths_le {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    l ^ (9 / 10 : ℝ) ≤ Real.sqrt l := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num)

private theorem lam_mul_le {l z : ℝ} (hl : 0 < l) (hz : z ≤ l ^ (-(1 / 10 : ℝ))) :
    l * z ≤ l ^ (9 / 10 : ℝ) := by
  have : l ^ (9 / 10 : ℝ) = l * l ^ (-(1 / 10 : ℝ)) := by
    conv_lhs => rw [show (9 / 10 : ℝ) = 1 + -(1 / 10) by norm_num, Real.rpow_add hl, Real.rpow_one]
  rw [this]
  exact mul_le_mul_of_nonneg_left hz hl.le

private theorem sqrt_small {l : ℝ} (h : l ≤ 1 / 1000000) : Real.sqrt l ≤ 1 / 1000 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  norm_num
  linarith only [h]

end Auxiliary643

open Auxiliary643

set_option linter.unusedVariables false in
/-- Each earlier log time is represented by its subcritical intensity. -/
theorem clock_thinning_past_log_time_window_of_inputs
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
          ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryHistory L δ (max 2 M_B) c₀ K K' T →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let lam := flowLambda L β
              let dlam := timeDeriv L (flowLambda L) β
              DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
              0 < lam ∧ 0 < clockScale L β ∧
              0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
              |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
              10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
              cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
              (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
                C_A * lam ^ A)
    (h_clock_entry_reciprocal_coupling_and_log_window :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∀ A : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let timeMinusLog (t : ℝ) := t - A * Real.log (C * ((rangeCount L : ℝ) + t))
          StrictMonoOn timeMinusLog (Set.Ici (entryS0 L)) ∧
          (∀ t : ℝ, entryS0 L ≤ t → entryS0 L / 2 < timeMinusLog t) ∧
          ∀ T : ℝ, EntryHistory L δ (max 2 M_B) c₀ K K' T →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              0 < flowLambda L β ∧
              (flowLambda L β)⁻¹ ≤ C * ((rangeCount L : ℝ) + flowTime L β))
    (h_clock_thinning_exact_intensity_shift :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β γ : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (z : ℝ) (hz : z ∈ Set.Icc 0 (clockScale L β))
        (hγ : 1 - Real.exp (-((γ : ℝ) * entryJ L)) =
          (1 - Real.exp (-((β : ℝ) * entryJ L))) * (1 - z / clockScale L β)),
        let gx := flowG L β * chiReal L β
        let D := (rangeCount L : ℝ)
        0 < gx ∧ 0 < clockScale L β ∧ γ ≤ β ∧
        gx * ((β : ℝ) - (γ : ℝ)) = D * gx * Real.log (1 + z / (D * gx)) ∧
        gx * ((β : ℝ) - (γ : ℝ)) ≤ z)
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z : ℝ, 0 ≤ z → z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
          let t := flowTime L β
          let vₛ := Real.log (1 + 4 * z)
          let p (b : ℝ≥0) := 1 - Real.exp (-((b : ℝ) * entryJ L))
          z < clockScale L β ∧
          ∃ βₛ : ℝ≥0, βₛ ≤ β ∧ flowTime L βₛ = t - vₛ ∧
            (∀ v ∈ Set.Icc 0 vₛ, entryS0 L / 2 ≤ t - v ∧
              ∃ b : ℝ≥0, βₛ ≤ b ∧ b ≤ β ∧ flowTime L b = t - v ∧
                flowLambda L b ≤ 2 * flowLambda L β ∧ flowG L b ≤ 2 * flowG L β) ∧
            flowG L β * chiReal L β * ((β : ℝ) - (βₛ : ℝ)) ≥ 2 * z ∧
            ∃ γ : ℝ≥0, 0 < γ ∧ βₛ ≤ γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) := by
  obtain ⟨C, cₑ, hC, hcₑ, hSC⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨C_A, hCA, N1, hSC1⟩ := hSC 1
  obtain ⟨C', hC', hCL⟩ := h_clock_entry_reciprocal_coupling_and_log_window δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨N2, hCL2⟩ := hCL 2
  refine ⟨max (max N1 N2) (max 1 ⌈(1000000 + (C_A + 1) ^ 2) / c₀⌉₊), ?_⟩
  intro L hLge T hist hSB β hβ hs0 htT z hz0 hzl
  dsimp only
  generalize hvs : Real.log (1 + 4 * z) = vs
  have hLge' : max 1 ⌈(1000000 + (C_A + 1) ^ 2) / c₀⌉₊ ≤ L := (le_max_right _ _).trans hLge
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLge'
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨b0, hb0half, hb0le, hb0t⟩ := Auxiliary269.exists_entry_time hL1 hβ hs0
  have hβ0 : (0 : ℝ) < β := by linarith
  have hlam : 0 < flowLambda L β := flowLambda_pos hL1 hβ0 hβ'
  have hD : (L : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast le_rangeCount L
  have hs02 := two_le_entryS0 hL1
  have hδ := hist.1.2.1
  have hδ0 := hist.1.1
  -- smallness of the coupling from the entry value
  have hb0pos : 0 < b0 := by linarith
  let β₀ : ℝ≥0 := ⟨b0, by linarith⟩
  have hβ₀le : β₀ ≤ β := hb0le
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hβ₀le).trans_lt hβ
  have hent := hist.2 β₀ hβ₀ (by
      show entryS0 L / 2 ≤ flowTime L b0
      rw [hb0t]; linarith only [hs02]) (by
      show flowTime L b0 ≤ entryS0 L
      rw [hb0t])
  have hlam0 : flowLambda L b0 ≤ c₀⁻¹ * entryJ L := hent.2.2.1
  have hl0pos : 0 < flowLambda L b0 := flowLambda_pos hL1 hb0pos (by
    exact (ENNReal.ofReal_le_ofReal hb0le).trans_lt hβ')
  have hcmp := inv_lambda_secant hist.1 hL1 hb0le hb0pos hβ' (by
      rw [hb0t]; linarith only [hs02]) htT
  have hDpos : (0 : ℝ) < rangeCount L := by
    have : 1 ≤ L := hL1
    exact_mod_cast (hL1.trans (le_rangeCount L))
  have hej : entryJ L = ((rangeCount L : ℕ) : ℝ)⁻¹ := rfl
  have hinv : c₀ * (rangeCount L : ℝ) ≤ (flowLambda L β)⁻¹ := by
    have h1 : (c₀⁻¹ * entryJ L)⁻¹ ≤ (flowLambda L b0)⁻¹ := inv_anti₀ hl0pos hlam0
    have h2 : (c₀⁻¹ * entryJ L)⁻¹ = c₀ * (rangeCount L : ℝ) := by
      rw [hej, mul_inv, inv_inv, inv_inv]
    have h3 : 0 ≤ (flowTime L β - flowTime L b0) * (21 / 2 - δ) := by
      apply mul_nonneg
      · rw [hb0t]; linarith only [hs0]
      · norm_num at hδ; linarith only [hδ]
    linarith only [h1, h2, h3, hcmp.1]
  have hcD : 1000000 + (C_A + 1) ^ 2 ≤ c₀ * (rangeCount L : ℝ) := by
    have h1 : (1000000 + (C_A + 1) ^ 2) / c₀ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hLge')
    rw [div_le_iff₀ hc₀] at h1
    nlinarith only [h1, hD, hc₀]
  have hlamΛ : flowLambda L β * (1000000 + (C_A + 1) ^ 2) ≤ 1 := by
    calc flowLambda L β * (1000000 + (C_A + 1) ^ 2) ≤ flowLambda L β * (c₀ * (rangeCount L : ℝ)) :=
          mul_le_mul_of_nonneg_left hcD hlam.le
      _ ≤ flowLambda L β * (flowLambda L β)⁻¹ := mul_le_mul_of_nonneg_left hinv hlam.le
      _ = 1 := mul_inv_cancel₀ hlam.ne'
  have hlam6 : flowLambda L β ≤ 1 / 1000000 := by
    have : 0 ≤ (C_A + 1) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [hlamΛ, hlam, this]
  have hlamCA : flowLambda L β ≤ (1 / (C_A + 1)) ^ 2 := by
    have hpos : 0 < (C_A + 1) ^ 2 := by positivity
    rw [one_div_pow, le_div_iff₀ hpos]
    nlinarith only [hlamΛ, hlam, hpos]
  have hlam1 : flowLambda L β ≤ 1 := by linarith only [hlam6]
  have hu1 : flowLambda L β ^ (9 / 10 : ℝ) ≤ 1 / 1000 :=
    (rpow_nine_tenths_le hlam hlam1).trans (sqrt_small hlam6)
  have hu2 : flowLambda L β ^ (9 / 10 : ℝ) ≤ 1 / (C_A + 1) := by
    refine (rpow_nine_tenths_le hlam hlam1).trans ?_
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hlamCA⟩
  have hlz : flowLambda L β * z ≤ flowLambda L β ^ (9 / 10 : ℝ) := lam_mul_le hlam hzl
  -- first conclusion
  have hN1 : N1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLge)
  have hN2 : N2 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLge)
  have hSC' := hSC1 L hN1 T hist hSB β hβ hs0 htT
  obtain ⟨-, -, -, -, -, hnpos, hgxpos, -, -, -, -, hninv⟩ := hSC'
  have hzn : z < clockScale L β := by
    by_contra hge
    rw [not_lt] at hge
    rw [Real.rpow_one] at hninv
    have h1 : (clockScale L β)⁻¹ ≤ C_A * flowLambda L β := by
      have := inv_nonneg.mpr hgxpos.le
      linarith only [hninv, this]
    have h2 : 1 ≤ z * (clockScale L β)⁻¹ := by
      calc (1 : ℝ) = clockScale L β * (clockScale L β)⁻¹ := (mul_inv_cancel₀ hnpos.ne').symm
        _ ≤ z * (clockScale L β)⁻¹ :=
          mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr hnpos.le)
    have h3 : z * (clockScale L β)⁻¹ ≤ C_A * (flowLambda L β * z) := by
      calc z * (clockScale L β)⁻¹ ≤ z * (C_A * flowLambda L β) :=
            mul_le_mul_of_nonneg_left h1 hz0
        _ = C_A * (flowLambda L β * z) := by ring
    have h4 : C_A * (flowLambda L β * z) ≤ C_A * (1 / (C_A + 1)) :=
      mul_le_mul_of_nonneg_left (hlz.trans hu2) hCA.le
    have h5 : C_A * (1 / (C_A + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith only [hCA])]
      linarith only
    linarith only [h2, h3, h4, h5]
  -- the time window stays above half the entry time
  have hCL' := hCL2 L hN2
  dsimp only at hCL'
  obtain ⟨-, hgt, hrest⟩ := hCL'
  obtain ⟨-, hinvC⟩ := hrest T hist hSB β hβ hs0 htT
  have hvs0 : 0 ≤ vs := by
    rw [← hvs]; exact Real.log_nonneg (by linarith only [hz0])
  have hvs4 : vs ≤ 4 * z := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * z by linarith only [hz0])
    rw [← hvs]; linarith only [this]
  have h1e6 : (1000000 : ℝ) ≤ (flowLambda L β)⁻¹ := by
    have := inv_anti₀ hlam hlam6
    norm_num at this
    exact this
  have hz_inv : z ≤ (flowLambda L β)⁻¹ := by
    have h1 : flowLambda L β ^ (-(1 / 10 : ℝ)) ≤ flowLambda L β ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact hzl.trans h1
  have hvsY : vs ≤ 2 * Real.log (C' * ((rangeCount L : ℝ) + flowTime L β)) := by
    have hY0 : 0 < C' * ((rangeCount L : ℝ) + flowTime L β) :=
      lt_of_lt_of_le (by linarith only [h1e6]) (h1e6.trans hinvC)
    have h5 : 1 + 4 * z ≤ 5 * C' * ((rangeCount L : ℝ) + flowTime L β) := by
      have := hinvC
      linarith only [hz_inv, this, h1e6]
    have h6 : Real.log 5 ≤ Real.log (C' * ((rangeCount L : ℝ) + flowTime L β)) :=
      Real.log_le_log (by norm_num) (by linarith only [h1e6, hinvC])
    have h7 : Real.log (1 + 4 * z) ≤ Real.log (5 * C' * ((rangeCount L : ℝ) + flowTime L β)) :=
      Real.log_le_log (by linarith only [hz0]) h5
    rw [mul_assoc, Real.log_mul (by norm_num) hY0.ne'] at h7
    rw [← hvs]
    linarith only [h6, h7]
  have hts : entryS0 L / 2 < flowTime L β - vs := by
    have := hgt (flowTime L β) hs0
    linarith only [this, hvsY]
  -- the earlier intensity
  have hhalf_lt : flowTime L (1 / 2) < 1 := Auxiliary269.flowTime_half_lt hL1
  have h12β : (1 / 2 : ℝ) ≤ β := by linarith only [hb0half, hb0le]
  have hcont := continuousOn_flowTime hL1 (a := 1 / 2) (by norm_num) hβ'
  obtain ⟨b, hb, hbt⟩ := intermediate_value_Icc h12β hcont
    (show flowTime L β - vs ∈ Set.Icc (flowTime L (1 / 2)) (flowTime L β) from
      ⟨by linarith only [hhalf_lt, hts, hs02], by linarith only [hvs0]⟩)
  have hbpos : 0 < b := by linarith only [hb.1]
  let βs : ℝ≥0 := ⟨b, hbpos.le⟩
  have hβsc : (βs : ℝ) = b := rfl
  have hβsβ : βs ≤ β := by
    rw [← NNReal.coe_le_coe, hβsc]; exact hb.2
  have hbt' : flowTime L βs = flowTime L β - vs := by rw [hβsc]; exact hbt
  have hsa : entryS0 L / 2 ≤ flowTime L b := by rw [hbt]; exact hts.le
  have hu := hu1
  have hlv : flowLambda L β * vs ≤ 4 * flowLambda L β ^ (9 / 10 : ℝ) := by
    calc flowLambda L β * vs ≤ flowLambda L β * (4 * z) :=
          mul_le_mul_of_nonneg_left hvs4 hlam.le
      _ = 4 * (flowLambda L β * z) := by ring
      _ ≤ 4 * flowLambda L β ^ (9 / 10 : ℝ) := by linarith only [hlz]
  have hW1 : 22 * flowLambda L β * (flowTime L β - flowTime L b) ≤ 1 := by
    rw [hbt]
    have : flowTime L β - (flowTime L β - vs) = vs := by ring
    rw [this]
    nlinarith only [hlv, hu]
  have hW2 : 8 * flowLambda L β * (flowTime L β - flowTime L b) ≤ 1 / 2 := by
    rw [hbt]
    have : flowTime L β - (flowTime L β - vs) = vs := by ring
    rw [this]
    nlinarith only [hlv, hu]
  have hwin := window_compare hist.1 hL1 (βs := b) (β := β) hb.2 hbpos hβ' hsa htT hW1 hW2
  have hgap := beta_gap hL1 hb.2 hbpos hβ' (fun x hx => (hwin x hx).2)
  have hχ := chiReal_pos hβ'
  have hGβ := flowG_pos_real hL1 hβ0 hβ'
  have hgx : 0 < flowG L β * chiReal L β := mul_pos hGβ hχ
  have hE : Real.exp (-flowTime L β) * chiReal L β = 1 := by
    rw [Real.exp_neg, exp_flowTime hβ']
    exact inv_mul_cancel₀ hχ.ne'
  have hgap2 : flowG L β * chiReal L β * ((β : ℝ) - (βs : ℝ)) ≥ 2 * z := by
    have e1 : Real.exp (-flowTime L b) = Real.exp (-flowTime L β) * (1 + 4 * z) := by
      rw [hbt, show -(flowTime L β - vs) = -flowTime L β + vs by ring, Real.exp_add, ← hvs,
        Real.exp_log (by linarith only [hz0])]
    have e2 : chiReal L β * (Real.exp (-flowTime L b) - Real.exp (-flowTime L β)) = 4 * z := by
      rw [e1]
      linear_combination (4 * z) * hE
    have h3 := mul_le_mul_of_nonneg_left hgap hχ.le
    rw [e2] at h3
    rw [hβsc]
    nlinarith only [h3]
  -- the thinned intensity
  have hjpos : 0 < entryJ L := by rw [hej]; exact inv_pos.mpr hDpos
  have hpβ0 : 0 < 1 - Real.exp (-((β : ℝ) * entryJ L)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have := mul_pos hβ0 hjpos
    linarith only [this]
  have hpβ1 : 1 - Real.exp (-((β : ℝ) * entryJ L)) ≤ 1 := by
    have := Real.exp_pos (-((β : ℝ) * entryJ L))
    linarith only [this]
  have hzn0 : 0 ≤ z / clockScale L β := div_nonneg hz0 hnpos.le
  have hzn1 : z / clockScale L β < 1 := (div_lt_one hnpos).mpr hzn
  set q := (1 - Real.exp (-((β : ℝ) * entryJ L))) * (1 - z / clockScale L β) with hq
  have hq0 : 0 < q := mul_pos hpβ0 (by linarith only [hzn1])
  have hq1 : q < 1 := by
    have : q ≤ 1 - Real.exp (-((β : ℝ) * entryJ L)) := by
      rw [hq]
      nlinarith only [hpβ0, hzn0]
    have h2 := Real.exp_pos (-((β : ℝ) * entryJ L))
    linarith only [this, h2]
  have hlog : Real.log (1 - q) < 0 := Real.log_neg (by linarith only [hq1]) (by linarith only [hq0])
  let γr : ℝ := -Real.log (1 - q) * (rangeCount L : ℝ)
  have hγr : 0 < γr := mul_pos (by linarith only [hlog]) hDpos
  let γ : ℝ≥0 := ⟨γr, hγr.le⟩
  have hγc : (γ : ℝ) = γr := rfl
  have hγpos : 0 < γ := by rw [← NNReal.coe_pos, hγc]; exact hγr
  have hγeq : 1 - Real.exp (-((γ : ℝ) * entryJ L)) =
      (1 - Real.exp (-((β : ℝ) * entryJ L))) * (1 - z / clockScale L β) := by
    rw [← hq, hγc]
    have : -(γr * entryJ L) = Real.log (1 - q) := by
      simp only [γr, hej]
      field_simp
    rw [this, Real.exp_log (by linarith only [hq1])]
    ring
  have hshift := h_clock_thinning_exact_intensity_shift L hL1 β γ
    (NNReal.coe_pos.mp hβ0) hβ z ⟨hz0, hzn.le⟩ hγeq
  obtain ⟨-, -, hγβ, -, hle⟩ := hshift
  have hβsγ : βs ≤ γ := by
    by_contra hlt
    rw [not_le, ← NNReal.coe_lt_coe, hβsc] at hlt
    have h1 : flowG L β * chiReal L β * ((β : ℝ) - (b)) <
        flowG L β * chiReal L β * ((β : ℝ) - (γ : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith only [hlt]) hgx
    rw [hβsc] at hgap2
    linarith only [h1, hgap2, hle, hz0]
  refine ⟨hzn, βs, hβsβ, hbt', ?_, hgap2, γ, hγpos, hβsγ, hγβ, hγeq⟩
  intro v hv
  have hvt : entryS0 L / 2 ≤ flowTime L β - v := by linarith only [hts, hv.2]
  refine ⟨hvt, ?_⟩
  have hcont2 := continuousOn_flowTime hL1 hbpos hβ'
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hb.2 hcont2
    (show flowTime L β - v ∈ Set.Icc (flowTime L b) (flowTime L β) from
      ⟨by rw [hbt]; linarith only [hv.2], by linarith only [hv.1]⟩)
  have hx0 : 0 ≤ x := by linarith only [hbpos, hx.1]
  let xn : ℝ≥0 := ⟨x, hx0⟩
  have hxc : (xn : ℝ) = x := rfl
  refine ⟨xn, ?_, ?_, by rw [hxc]; exact hxt, by rw [hxc]; exact (hwin x hx).1,
    by rw [hxc]; exact (hwin x hx).2⟩
  · rw [← NNReal.coe_le_coe, hβsc, hxc]; exact hx.1
  · rw [← NNReal.coe_le_coe, hxc]; exact hx.2

end Z6

end
