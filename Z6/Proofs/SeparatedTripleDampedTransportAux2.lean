module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockStoppedScaleConsequencesAux

/-!
# Separated triples, damped transport: the intensity window and the flow calculus

The stopped intensity window `[β_y, β]`, the derivatives of `t`, `χ`, `G` and of the normalized
count `H / (G³ χ)`, the damping inequality and compactness bounds on the window.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary427

private noncomputable abbrev lookbackExponent : ℝ := 2 * (11 / 5000)

private theorem chi_derivative {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (chiReal L) (flowG L x * chiReal L x ^ 2) x ∧
      0 < flowG L x * chiReal L x ^ 2 := by
  have hG := Auxiliary243.flowG_pos hL hsub
  rw [Real.coe_toNNReal x hx.le] at hG
  have hp := mul_pos hG (sq_pos_of_pos (chiReal_pos hsub))
  have he : deriv (chiReal L) x = flowG L x * chiReal L x ^ 2 := by
    rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hx),
      div_mul_cancel₀ _ (pow_ne_zero _ (chiReal_pos hsub).ne')]
  exact ⟨he ▸ (differentiableAt_of_deriv_ne_zero (he.trans_ne hp.ne')).hasDerivAt, hp⟩

private theorem reciprocal_step {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ}
    {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' T)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L a) (ht : flowTime L b ≤ T) :
    (flowLambda L b)⁻¹ ≤ (flowLambda L a)⁻¹ + 11 * (flowTime L b - flowTime L a) := by
  let f (x : ℝ) := (flowLambda L x)⁻¹ - 11 * flowTime L x
  have hδ := H.1.2.1
  have hder (x : ℝ) (hx : x ∈ Icc a b) : ∃ d ≤ 0, HasDerivAt f d x := by
    have hx0 := ha.trans_le hx.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    have hsx := hs.trans (Auxiliary269.flowTime_mono_real ha.le hx.1 hxc)
    have hxt := (Auxiliary269.flowTime_mono_real hx0.le hx.2 hb).trans ht
    have hrate := abs_le.mp ((H.1.2.2.2 x hx0.le hxc hsx hxt).2.2.1)
    let lam := flowLambda L x
    let c := flowG L x * chiReal L x
    let m := deriv (flowLambda L) x
    have hlam : 0 < lam := flowLambda_pos hL hx0 hxc
    have hG := Auxiliary243.flowG_pos hL hxc
    rw [Real.coe_toNNReal x hx0.le] at hG
    have hc : 0 < c := mul_pos hG (chiReal_pos hxc)
    rw [timeDeriv_eq _ hx0.le hxc, derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at hrate
    change -(δ) ≤ m / c / lam ^ 2 + 21 / 2 ∧ m / c / lam ^ 2 + 21 / 2 ≤ δ at hrate
    have hm : m ≠ 0 := by
      intro hm
      rw [hm, zero_div, zero_div] at hrate
      linarith only [hrate.2, hδ]
    have hm' : HasDerivAt (flowLambda L) m x := (differentiableAt_of_deriv_ne_zero hm).hasDerivAt
    have hc' : HasDerivAt (flowTime L) c x := by
      have he := derivWithin_flowTime hx0.le hxc
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at he
      change deriv (flowTime L) x = c at he
      exact he ▸ (differentiableAt_of_deriv_ne_zero (he.trans_ne hc.ne')).hasDerivAt
    refine ⟨-m / lam ^ 2 - 11 * c, ?_, (hm'.fun_inv hlam.ne').sub (hc'.const_mul 11)⟩
    have hr : -m / lam ^ 2 / c ≤ 11 := by
      have he : -m / lam ^ 2 / c = -(m / c / lam ^ 2) := by ring
      rw [he]
      linarith only [hrate.1, hδ]
    linarith only [(div_le_iff₀ hc).mp hr]
  have hmon : AntitoneOn f (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => let ⟨_, _, h⟩ := hder x hx; h.continuousAt.continuousWithinAt)
      (fun x hx => let ⟨_, _, h⟩ := hder x (interior_subset hx); h.differentiableAt.differentiableWithinAt)
      (fun x hx => by obtain ⟨_, hn, h⟩ := hder x (interior_subset hx); rwa [h.deriv])
  have hm := hmon ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [f] at hm
  linarith

private theorem entry_threshold {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L →
      let B := (rangeCount L : ℝ) / c₀
      4 ≤ B ∧ lookbackExponent * Real.log B ≤ entryS0 L / 2 ∧
        2 < entryS0 L ∧ c₀⁻¹ * entryJ L ≤ 1 / 4 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (max (4 / c₀) (-Real.log c₀)))
  refine ⟨N, fun L hL hL₁ => ?_⟩
  dsimp only
  let m := Real.log (rangeCount L)
  have hm₄' : 4 / c₀ ≤ m := (le_max_left _ _).trans (hN L hL)
  have hm₄ : 4 ≤ m := ((le_div_iff₀ hc₀).mpr (by linarith only [hc₀₁])).trans hm₄'
  have hmc : -Real.log c₀ ≤ m := (le_max_right _ _).trans (hN L hL)
  have hr : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL₁
  have hB : (rangeCount L : ℝ) ≤ rangeCount L / c₀ :=
    (le_div_iff₀ hc₀).mpr (mul_le_of_le_one_right hr.le hc₀₁)
  have hmB : 4 ≤ (rangeCount L : ℝ) := by
    have h := Real.add_one_le_exp m
    rw [Real.exp_log hr] at h
    linarith only [h, hm₄]
  refine ⟨hmB.trans hB, ?_, ?_, ?_⟩
  · rw [Real.log_div hr.ne' hc₀.ne', entryS0_eq]
    change lookbackExponent * (m - Real.log c₀) ≤ (1 + m) ^ 2 / 2
    have hm : lookbackExponent * (m - Real.log c₀) ≤ m := by
      change (2 * (11 / 5000 : ℝ)) * (m - Real.log c₀) ≤ m
      linarith only [hmc, hm₄]
    exact hm.trans (by nlinarith only [sq_nonneg m])
  · rw [entryS0_eq]
    change 2 < (1 + m) ^ 2
    nlinarith only [hm₄, sq_nonneg m]
  · have h := Real.add_one_le_exp m
    rw [Real.exp_log hr] at h
    have hD : 4 / c₀ ≤ (rangeCount L : ℝ) := by linarith only [h, hm₄']
    have hCD : 4 ≤ c₀ * (rangeCount L : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hc₀).mp hD
    rw [entryJ, ← mul_inv, one_div]
    exact (inv_le_inv₀ (mul_pos hc₀ hr) (by norm_num : (0 : ℝ) < 4)).mpr hCD

private theorem window_facts {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ}
    {K K' : ℕ → ℝ} (hc₀ : 0 < c₀) (H : EntryHistory L δ M c₀ K K' T)
    (hB : 4 ≤ (rangeCount L : ℝ) / c₀)
    (hlog : lookbackExponent * Real.log ((rangeCount L : ℝ) / c₀) ≤ entryS0 L / 2)
    (hentry : 2 < entryS0 L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ht : entryS0 L ≤ flowTime L β)
    (hT : flowTime L β ≤ T)
    (hy : chiReal L βy = chiReal L β * flowLambda L β ^ lookbackExponent) :
    0 < (βy : ℝ) ∧ entryS0 L / 2 ≤ flowTime L βy ∧
      (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowLambda L b ≤ 2 * flowLambda L β) ∧
      StrictMonoOn (chiReal L) (Icc (βy : ℝ) (β : ℝ)) := by
  let d := flowLambda L β
  let B := (rangeCount L : ℝ) / c₀
  have hB0 : 0 < B := (by norm_num : (0 : ℝ) < 4).trans_le hB
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hbpos, -⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ ht hT
  have hd : 0 < d := flowLambda_pos hL (by linarith only [hbpos]) hβ'
  obtain ⟨b₀, hb₀pos, hb₀β, hb₀t⟩ := Auxiliary269.exists_entry_time hL hβ ht
  have hb₀' : ENNReal.ofReal b₀ < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hb₀β).trans_lt hβ'
  have hb₀coe : (b₀.toNNReal : ℝ) = b₀ := Real.coe_toNNReal _ (by linarith only [hb₀pos])
  have hb₀half : entryS0 L / 2 ≤ flowTime L b₀ := by linarith only [hb₀t, hentry]
  have hlower := (H.2 b₀.toNNReal hb₀' (by rwa [hb₀coe]) (by rw [hb₀coe, hb₀t])).2.1
  rw [hb₀coe] at hlower
  have hb₀inv : (flowLambda L b₀)⁻¹ ≤ B := by
    have h := (inv_le_inv₀ (flowLambda_pos hL (by linarith only [hb₀pos]) hb₀')
      (mul_pos hc₀ (entryJ_pos hL))).mpr hlower
    simpa only [B, entryJ, mul_inv, inv_inv, div_eq_mul_inv, mul_comm] using h
  have hrec := reciprocal_step hL H (by linarith only [hb₀pos]) hb₀β hβ' hb₀half hT
  rw [hb₀t] at hrec
  let w := flowTime L β - entryS0 L
  have hw : 0 ≤ w := sub_nonneg.mpr ht
  have hup : d⁻¹ ≤ B + 11 * w := by linarith only [hrec, hb₀inv]
  have hlook : lookbackExponent * Real.log d⁻¹ ≤ flowTime L β - entryS0 L / 2 := by
    have hp : 0 < 1 + 11 * w / B := by positivity
    have he : B + 11 * w = B * (1 + 11 * w / B) := by field_simp
    have hh := Real.log_le_log (inv_pos.mpr hd) hup
    rw [he, Real.log_mul hB0.ne' hp.ne'] at hh
    have hh' := Real.log_le_sub_one_of_pos hp
    have hw' : lookbackExponent * (11 * w / B) ≤ w := by
      rw [← mul_div_assoc, div_le_iff₀ hB0]
      have := mul_le_mul_of_nonneg_right (show lookbackExponent * 11 ≤ B from
        (by norm_num [lookbackExponent] : lookbackExponent * 11 ≤ 4).trans hB) hw
      linarith only [this]
    have hk : 0 ≤ lookbackExponent := by norm_num [lookbackExponent]
    dsimp only [w] at hw'
    linarith only [mul_le_mul_of_nonneg_left hh hk, mul_le_mul_of_nonneg_left hh' hk, hw', hlog]
  have hgap : flowTime L β - flowTime L βy = lookbackExponent * Real.log d⁻¹ := by
    change Real.log (chiReal L β) - Real.log (chiReal L βy) = _
    rw [hy, Real.log_mul (chiReal_pos hβ').ne' (Real.rpow_pos_of_pos hd _).ne',
      Real.log_rpow hd, Real.log_inv]
    ring
  have hyhalf : entryS0 L / 2 ≤ flowTime L βy := by linarith only [hgap, hlook]
  have hypos : 0 < (βy : ℝ) := by
    by_contra! h
    have hc := (ENNReal.ofReal_le_ofReal hbpos).trans_lt hβ'
    have hn := Auxiliary269.flowTime_mono_real βy.coe_nonneg (h.trans (by norm_num : (0 : ℝ) ≤ 1 / 2)) hc
    linarith only [hn, Auxiliary269.flowTime_half_lt hL, hyhalf, hentry]
  refine ⟨hypos, hyhalf, ?_, ?_⟩
  · intro b hyb hbβ
    have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbβ).trans_lt hβ
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
    have hbpos := hypos.trans_le (NNReal.coe_le_coe.mpr hyb)
    have hbhalf := hyhalf.trans (Auxiliary269.time_mono hyb (susceptibility_lt_top hb).ne)
    have hd' := flowLambda_pos hL hbpos hb'
    have hrec := reciprocal_step hL H hbpos (NNReal.coe_le_coe.mpr hbβ) hβ' hbhalf hT
    have hgapb := Auxiliary269.time_mono hyb (susceptibility_lt_top hb).ne
    have hlog' := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    have hcoeff : 11 * lookbackExponent ≤ 1 / 2 := by norm_num [lookbackExponent]
    have he : (2 * d)⁻¹ ≤ (flowLambda L b)⁻¹ := by
      rw [mul_inv]
      change (2 : ℝ)⁻¹ * d⁻¹ ≤ _
      have hd1 := mul_le_mul_of_nonneg_right hcoeff (inv_pos.mpr hd).le
      norm_num at hd1 ⊢
      linarith only [hrec, hgapb, hgap, hd1,
        mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 11 * lookbackExponent by norm_num [lookbackExponent])]
    exact (inv_le_inv₀ (mul_pos (by norm_num) hd) hd').mp he
  · have hh (b : ℝ) (hb : b ∈ Icc (βy : ℝ) (β : ℝ)) :=
      chi_derivative hL (hypos.trans_le hb.1) ((ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ')
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun b hb => (hh b hb).1.continuousAt.continuousWithinAt)
      (fun b hb => by rw [(hh b (interior_subset hb)).1.deriv]; exact (hh b (interior_subset hb)).2)

/-- The stopped window, for all large `L`: `β_y > 0`, the lower time bound, `λ_b ≤ 2 λ` on the
window, the strict monotonicity of `χ` there, and `0 < λ ≤ 10⁻⁴⁴`. -/
theorem window {δ M c₀ : ℝ} {K K' : ℕ → ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → 1 ≤ L ∧ ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β βy : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        chiReal L βy = chiReal L β * flowLambda L β ^ (2 * (11 / 5000 : ℝ)) →
        0 < (βy : ℝ) ∧ entryS0 L / 2 ≤ flowTime L βy ∧
          (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowLambda L b ≤ 2 * flowLambda L β) ∧
          StrictMonoOn (chiReal L) (Icc (βy : ℝ) (β : ℝ)) ∧ 0 < flowLambda L β ∧
          flowLambda L β ≤ (1 / 10) ^ 44 := by
  obtain ⟨N₁, hN₁⟩ := entry_threshold hc₀ hc₀₁
  obtain ⟨N₂, hN₂⟩ := Auxiliary269.exists_entryJ_small hc₀ (η := (1 / 10) ^ 44) (by norm_num)
  refine ⟨max 1 (max N₁ N₂), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLN₁ : N₁ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLN₂ : N₂ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  refine ⟨hL1, fun T H β βy hβ ht hT hy => ?_⟩
  obtain ⟨hB, hlog, hentry, -⟩ := hN₁ L hLN₁ hL1
  obtain ⟨h1, h2, h3, h4⟩ := window_facts hL1 hc₀ H hB hlog hentry hβ ht hT hy
  obtain ⟨hbpos, hdhi⟩ := Auxiliary269.lambda_le_of_stopped hL1 H hβ ht hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  exact ⟨h1, h2, h3, h4, flowLambda_pos hL1 (by linarith only [hbpos]) hβ',
    hdhi.trans (hN₂ L hLN₂ hL1)⟩

/-! ### The flow calculus at a positive subcritical intensity -/

theorem flowG_pos_real {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t)
    (hc : ENNReal.ofReal t < criticalIntensity L) : 0 < flowG L t := by
  have hG := Auxiliary243.flowG_pos hL hc
  rwa [Real.coe_toNNReal t ht] at hG

/-- `χ' = G χ²`. -/
theorem hasDerivAt_chiReal {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t)
    (hc : ENNReal.ofReal t < criticalIntensity L) :
    HasDerivAt (chiReal L) (flowG L t * chiReal L t ^ 2) t :=
  (chi_derivative hL ht hc).1

/-- `t' = G χ` for the time `t = log χ`. -/
theorem hasDerivAt_flowTime {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t)
    (hc : ENNReal.ofReal t < criticalIntensity L) :
    HasDerivAt (flowTime L) (flowG L t * chiReal L t) t := by
  have hχ := chiReal_pos hc
  exact ((hasDerivAt_chiReal hL ht hc).log hχ.ne').congr_deriv (by field_simp)

/-- `G' = g · (G χ) · G`, with `g = (log G)'` the time derivative. -/
theorem hasDerivAt_flowG {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t)
    (hc : ENNReal.ofReal t < criticalIntensity L) :
    HasDerivAt (flowG L) (gRate L t * (flowG L t * chiReal L t) * flowG L t) t := by
  have hd := (Auxiliary645.differentiableAt_flowG ht hc).hasDerivAt
  have hG := flowG_pos_real hL ht.le hc
  have hχ := chiReal_pos hc
  have hlog := hd.log hG.ne'
  have hg : gRate L t = deriv (flowG L) t / flowG L t / (flowG L t * chiReal L t) := by
    rw [gRate, timeDeriv_eq _ ht.le hc, derivWithin_of_mem_nhds (Ici_mem_nhds ht), hlog.deriv]
  refine hd.congr_deriv ?_
  rw [hg]
  field_simp

/-- The derivative of the normalized count `k = H / (G³ χ) = χ³ H / (G³ χ⁴)`. -/
theorem hasDerivWithinAt_normalized {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t)
    (hc : ENNReal.ofReal t < criticalIntensity L) {H : ℝ → ℝ} {H' : ℝ} {s : Set ℝ}
    (hH : HasDerivWithinAt H H' s t) :
    HasDerivWithinAt (fun r => H r / (flowG L r ^ 3 * chiReal L r))
      ((H' - H t * (flowG L t * chiReal L t) * (3 * gRate L t + 1)) * chiReal L t ^ 3 /
        (flowG L t ^ 3 * chiReal L t ^ 4)) s t := by
  have hG := flowG_pos_real hL ht.le hc
  have hχ := chiReal_pos hc
  have hD := (((hasDerivAt_flowG hL ht hc).pow 3).mul
    (hasDerivAt_chiReal hL ht hc)).hasDerivWithinAt (s := s)
  have h := hH.div hD (by simp only [Pi.mul_apply, Pi.pow_apply]; positivity)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-! ### The damping inequality -/

theorem rpow_small {d : ℝ} (hd : 0 ≤ d) (hd44 : d ≤ (1 / 10) ^ 44) :
    d ^ (23 / 1000 : ℝ) ≤ 1 / 10 := by
  have h1 : d ^ (23 / 1000 : ℝ) ≤ ((1 / 10 : ℝ) ^ 44) ^ (23 / 1000 : ℝ) :=
    Real.rpow_le_rpow hd hd44 (by norm_num)
  have h2 : ((1 / 10 : ℝ) ^ 44) ^ (23 / 1000 : ℝ) = (1 / 10 : ℝ) ^ ((44 : ℝ) * (23 / 1000)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
  have h3 : (1 / 10 : ℝ) ^ ((44 : ℝ) * (23 / 1000)) ≤ (1 / 10 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h3
  exact h1.trans (h2.le.trans h3)

/-- The damping `3 g + 1` dominates the near-bridge loss `(2 m_V + 6 m_S)/n`. -/
theorem damping {n d gR lb δ : ℝ} (hn : 0 < n) (hd : 0 < d) (hd44 : d ≤ (1 / 10) ^ 44)
    (hninv : n⁻¹ ≤ d ^ 20) (hδ : δ ≤ 1e-5) (hlb : lb ≤ 2 * d) (hlb0 : 0 < lb)
    (hg : |gR / lb + 3| ≤ δ) :
    (2 * (⌈n / 100⌉₊ : ℝ) + 6 * (⌈n * d ^ (23 / 1000 : ℝ)⌉₊ : ℝ)) / n ≤ 3 * gR + 1 := by
  have hr := rpow_small hd.le hd44
  have hr0 : 0 ≤ d ^ (23 / 1000 : ℝ) := Real.rpow_nonneg hd.le _
  have hV : (⌈n / 100⌉₊ : ℝ) ≤ n / 100 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hS : (⌈n * d ^ (23 / 1000 : ℝ)⌉₊ : ℝ) ≤ n * d ^ (23 / 1000 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hd1 : d ≤ 1 / 1000 := hd44.trans (by norm_num)
  have hd20 : d ^ 20 ≤ d := pow_le_of_le_one hd.le (by linarith) (by norm_num)
  have hone : 1 ≤ d ^ 20 * n := by
    have := mul_le_mul_of_nonneg_right hninv hn.le
    rwa [inv_mul_cancel₀ hn.ne'] at this
  have hgl : (-3 - δ) * lb ≤ gR := by
    have h := (abs_le.mp hg).1
    have h' : -3 - δ ≤ gR / lb := by linarith
    rwa [le_div_iff₀ hlb0] at h'
  have hδ0 : -3 - δ ≥ -4 := by linarith [abs_nonneg (gR / lb + 3), hg]
  have hg2 : -(4 * (2 * d)) ≤ gR := by nlinarith
  rw [div_le_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left hr hn.le, mul_le_mul_of_nonneg_left hd20 hn.le]

/-! ### The inverse clock and compactness on the window -/

theorem strictMonoOn_flowTime {L : ℕ} {a b : ℝ} (hmono : StrictMonoOn (chiReal L) (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < chiReal L t) : StrictMonoOn (flowTime L) (Icc a b) :=
  fun _ hs _ ht hst => Real.log_lt_log (hpos _ hs) (hmono hs ht hst)

theorem bAt_flowTime {L : ℕ} {a b : ℝ} (hmono : StrictMonoOn (flowTime L) (Icc a b))
    {bAt : ℝ → ℝ≥0}
    (hbAt : ∀ s ∈ Icc (flowTime L a) (flowTime L b),
      (bAt s : ℝ) ∈ Icc a b ∧ flowTime L (bAt s) = s)
    {t : ℝ} (ht : t ∈ Icc a b) : (bAt (flowTime L t) : ℝ) = t := by
  have hs : flowTime L t ∈ Icc (flowTime L a) (flowTime L b) :=
    ⟨hmono.monotoneOn ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1,
      hmono.monotoneOn ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2⟩
  obtain ⟨h1, h2⟩ := hbAt _ hs
  exact hmono.injOn h1 ht h2

theorem exists_le_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ C, ∀ t ∈ Icc a b, f t ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf
  exact ⟨C, fun t ht => hC (mem_image_of_mem f ht)⟩

theorem exists_pos_le_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t) :
    ∃ m, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf
  exact ⟨f t₀, hpos t₀ ht₀, fun t ht => hmin ht⟩

/-- On a window of positive subcritical intensities, `χ`, `G`, `ζ` and `ξ²` are continuous. -/
theorem continuousOn_window {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 < a)
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    ContinuousOn (chiReal L) (Icc a b) ∧ ContinuousOn (flowG L) (Icc a b) ∧
      ContinuousOn (zetaReal L) (Icc a b) ∧ ContinuousOn (xiSqReal L) (Icc a b) := by
  have hc (t : ℝ) (ht : t ∈ Icc a b) : 0 < t ∧ ENNReal.ofReal t < criticalIntensity L :=
    ⟨ha.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb⟩
  have hχ : ContinuousOn (chiReal L) (Icc a b) := fun t ht =>
    (hasDerivAt_chiReal hL (hc t ht).1 (hc t ht).2).continuousAt.continuousWithinAt
  refine ⟨hχ, fun t ht => (hasDerivAt_flowG hL (hc t ht).1 (hc t ht).2).continuousAt.continuousWithinAt,
    ?_, ?_⟩
  · have hV : ContinuousOn (fun t => flowV L t * chiReal L t ^ 2) (Icc a b) :=
      (show ContinuousOn (flowV L) (Icc a b) from fun t ht =>
        (Auxiliary645.differentiableAt_flowV (hc t ht).1 (hc t ht).2).continuousAt.continuousWithinAt).mul
        (hχ.pow 2)
    refine hV.congr fun t ht => ?_
    have h0 := (chiReal_pos (hc t ht).2).ne'
    simp only [flowV]
    field_simp
  · have hS : ContinuousOn (fun t => flowS L t * chiReal L t) (Icc a b) :=
      (show ContinuousOn (flowS L) (Icc a b) from fun t ht =>
        (Auxiliary645.differentiableAt_flowS (hc t ht).1 (hc t ht).2).continuousAt.continuousWithinAt).mul
        hχ
    refine hS.congr fun t ht => ?_
    have h0 := (chiReal_pos (hc t ht).2).ne'
    simp only [flowS]
    field_simp

end Auxiliary427

end Z6
