module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables

/-!
# Availability of the stopped history

The reciprocal-coupling bounds control the logarithmic lookback and give the time bound. The lower
bound on growth makes the intensity increment after entry small.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The logarithmic entry scale is small relative to the range count, and large enough
for the lookback and intensity estimates. -/
private theorem history_entry_threshold {A c₀ c : ℝ} (hA : 0 ≤ A)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L →
      entryS0 L ≤ c₀ * (rangeCount L : ℝ) ∧
      11 * A ≤ (rangeCount L : ℝ) / c₀ ∧
      A * Real.log ((rangeCount L : ℝ) / c₀) ≤ entryS0 L / 2 ∧
      4 / c ≤ Real.exp (entryS0 L / 2) := by
  have hratio := (Real.tendsto_exp_div_pow_atTop 2).comp tendsto_log_rangeCount
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (hratio.eventually_ge_atTop (4 / c₀)).and <|
    tendsto_log_rangeCount.eventually_ge_atTop
      (max 1 (max (11 * A) (max (-Real.log c₀) (8 / c))))
  refine ⟨N, fun L hL hL₁ => ?_⟩
  let d : ℝ := Real.log (rangeCount L)
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL₁
  have hlog := hN L hL
  change 4 / c₀ ≤ Real.exp d / d ^ 2 ∧
    max 1 (max (11 * A) (max (-Real.log c₀) (8 / c))) ≤ d at hlog
  have hd₁ : 1 ≤ d := le_max_left _ _ |>.trans hlog.2
  have hlarge := le_max_right (1 : ℝ) _ |>.trans hlog.2
  have hdA : 11 * A ≤ d := le_max_left _ _ |>.trans hlarge
  have hdc₀ : -Real.log c₀ ≤ d := le_max_left _ _ |>.trans (le_max_right _ _ |>.trans hlarge)
  have hdc : 8 / c ≤ d := le_max_right _ _ |>.trans (le_max_right _ _ |>.trans hlarge)
  have hd : 0 < d := by linarith
  have hexp : Real.exp d = (rangeCount L : ℝ) := Real.exp_log hD
  have hs : entryS0 L = (1 + d) ^ 2 := entryS0_eq L
  have hs_sq_lower : d ^ 2 ≤ entryS0 L := by rw [hs]; nlinarith only [hd]
  have hs_sq_upper : entryS0 L ≤ 4 * d ^ 2 := by
    rw [hs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁) (show 0 ≤ 3 * d + 1 by linarith only [hd])]
  refine ⟨hs_sq_upper.trans ?_, ?_, ?_, ?_⟩
  · have hr := (le_div_iff₀ (sq_pos_of_pos hd)).mp hlog.1
    rw [hexp, div_mul_eq_mul_div, div_le_iff₀ hc₀] at hr
    simpa only [mul_comm c₀] using hr
  · apply hdA.trans
    apply (le_div_iff₀ hc₀).mpr
    have hm := mul_le_mul_of_nonneg_left hc₀1 hd.le
    rw [mul_one] at hm
    exact hm.trans (by linarith only [Real.add_one_le_exp d, hexp])
  · rw [Real.log_div hD.ne' hc₀.ne']
    change A * (d - Real.log c₀) ≤ entryS0 L / 2
    have hAd : 4 * A ≤ d := by linarith only [hA, hdA]
    have hlog_bound := mul_le_mul_of_nonneg_left (show d - Real.log c₀ ≤ 2 * d by
      linarith only [hdc₀]) hA
    nlinarith only [hlog_bound, mul_le_mul_of_nonneg_right hAd hd.le, hs_sq_lower]
  · have hds : d ≤ entryS0 L := by
      nlinarith only [hs_sq_lower, mul_le_mul_of_nonneg_right hd₁ hd.le]
    linarith only [hdc, hds, Real.add_one_le_exp (entryS0 L / 2),
      show 8 / c = 2 * (4 / c) by ring]

private theorem history_log_lookback {A B r t q : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hAB : 11 * A ≤ B) (hlog : A * Real.log B ≤ r / 2)
    (hrt : r ≤ t) (hq : 0 < q) (hupper : q ≤ B + 11 * (t - r)) :
    A * Real.log q ≤ t - r / 2 := by
  have hΔ : 0 ≤ t - r := sub_nonneg.mpr hrt
  have hfactor : 0 < 1 + 11 * (t - r) / B := by positivity
  have hsplit : B + 11 * (t - r) = B * (1 + 11 * (t - r) / B) := by
    field_simp
  have hsum := Real.log_le_log hq hupper
  rw [hsplit, Real.log_mul hB.ne' hfactor.ne'] at hsum
  have hlog_factor : Real.log (1 + 11 * (t - r) / B) ≤ 11 * (t - r) / B := by
    linarith only [Real.log_le_sub_one_of_pos hfactor]
  have hlinear : A * (11 * (t - r) / B) ≤ t - r := by
    rw [← mul_div_assoc, div_le_iff₀ hB, ← mul_assoc]
    simpa only [mul_comm A 11, mul_comm B] using mul_le_mul_of_nonneg_right hAB hΔ
  linarith only [mul_le_mul_of_nonneg_left hsum hA,
    mul_le_mul_of_nonneg_left hlog_factor hA, hlinear, hlog]

/-- A lower bound on the time derivative in intensity bounds the entire remaining
intensity increment by the initial exponential tail. -/
private theorem history_intensity_increment {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hspeed : ∀ x ∈ Icc a b, c * Real.exp (f x / 2) ≤ f' x) :
    b ≤ a + (2 / c) * Real.exp (-f a / 2) := by
  let g (x : ℝ) := x + (2 / c) * Real.exp (-f x / 2)
  let g' (x : ℝ) := 1 + (2 / c) * (Real.exp (-f x / 2) * (-f' x / 2))
  have hg (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt g (g' x) x :=
    (hasDerivAt_id x).add ((((hf x hx).neg.div_const 2).exp).const_mul (2 / c))
  have hg_nonpos (x : ℝ) (hx : x ∈ Icc a b) : g' x ≤ 0 := by
    have hneg : -f' x / 2 ≤ -(c * Real.exp (f x / 2)) / 2 := by
      linarith only [hspeed x hx]
    have hscale : 0 ≤ (2 : ℝ) / c := div_nonneg (by norm_num) hc.le
    calc
      g' x ≤ 1 + (2 / c) * (Real.exp (-f x / 2) * (-(c * Real.exp (f x / 2)) / 2)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hneg (Real.exp_pos (-f x / 2)).le) hscale) 1
      _ = 0 := by
        rw [neg_div, Real.exp_neg]
        field_simp
        ring
  have hanti : AntitoneOn g (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hg_nonpos x (interior_subset hx))
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (2 / c) * Real.exp (-f b / 2))).trans
    (hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)

set_option linter.unusedVariables false in
/-- The available history is the interval from s₀/2 to T. -/
theorem stopped_history_availability_of_inputs
    (h_stopped_reciprocal_coupling :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              let Δ := flowTime L βt - entryS0 L
              let lambda₀ := flowLambda L β₀
              let lambdaT := flowLambda L βt
              lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ)
    (h_stopped_growth_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              let θ₀ := (3 + δ) / (21 / 2 - δ)
              θ₀ < 0.287 ∧
              flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
              c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)
    (h_chi_bijection : ∀ (L : ℕ) (hL : 1 ≤ L),
      let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
      StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0)
    (W : ℝ) (hW : 0 ≤ W)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ Ct > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt)) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β := by
  obtain ⟨Nr, hNr⟩ := h_stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ng, hNg⟩ := h_stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀1
  -- The lookback with length coefficient 2 also bounds the inverse coupling by exp (t / 2).
  let A := max W 2
  have hWA : W ≤ A := le_max_left _ _
  have h2A : 2 ≤ A := le_max_right _ _
  have hA : 0 ≤ A := hW.trans hWA
  obtain ⟨N, hN⟩ := history_entry_threshold (c := c) hA hc₀ hc₀1
  refine ⟨1, zero_lt_one, max (max Nr Ng) (max N 1), fun L hL T history => ?_⟩
  have hNrL : Nr ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hNgL : Ng ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hNL : N ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL₁ : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨hsD, hAB, hlogB, hexp₀⟩ := hN L hNL hL₁
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL₁
  have hentry_one : 1 ≤ entryS0 L := one_le_pow₀ (one_le_entryR hL₁)
  have hentry_half : entryS0 L / 2 ≤ entryS0 L := by linarith only [hentry_one]
  let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
  have hI (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) : (β : ℝ) ∈ I := by
    exact ⟨β.coe_nonneg, by rwa [ENNReal.ofReal_coe_nnreal]⟩
  have hstrict : StrictMonoOn (flowTime L) I := by
    intro a ha b hb hab
    exact Real.log_lt_log (chiReal_pos ha.2) ((h_chi_bijection L hL₁).1 ha hb hab)
  have htime_image : flowTime L '' I = Ici 0 := (h_chi_bijection L hL₁).2.2
  have htime_exists (t : ℝ) (ht : 0 ≤ t) :
      ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t := by
    have ht_image : t ∈ flowTime L '' I := htime_image ▸ (show t ∈ Ici 0 from ht)
    obtain ⟨x, hx, hxt⟩ := ht_image
    refine ⟨x.toNNReal, ?_, ?_⟩
    · exact hx.2
    · rwa [Real.coe_toNNReal x hx.1]
  obtain ⟨β₀, hβ₀, ht₀⟩ := htime_exists (entryS0 L) (zero_le_one.trans hentry_one)
  have hentry₀ := history.2 β₀ hβ₀ (hentry_half.trans_eq ht₀.symm) ht₀.le
  have hβ₀low := hentry₀.2.2.2.1
  have hβ₀high := hentry₀.2.2.2.2.1
  have hlambda (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (hpos : 1 / 2 ≤ (β : ℝ)) : 0 < flowLambda L β :=
    flowLambda_pos hL₁ (by linarith only [hpos]) (hI β hβ).2
  have hrecip_entry (β : ℝ≥0) (hp : 0 < flowLambda L β)
      (hupper : flowLambda L β ≤ c₀⁻¹ * entryJ L) :
      entryS0 L ≤ (flowLambda L β)⁻¹ := by
    apply hsD.trans
    rw [le_inv_comm₀ (mul_pos hc₀ hD) hp, mul_inv, ← entryJ]
    exact hupper
  have hrecip₀_low := hrecip_entry β₀ (hlambda β₀ hβ₀ hβ₀low) hentry₀.2.2.1
  have hrecip₀_high : (flowLambda L β₀)⁻¹ ≤ (rangeCount L : ℝ) / c₀ := by
    have hbound := (inv_le_inv₀ (hlambda β₀ hβ₀ hβ₀low)
      (mul_pos hc₀ (entryJ_pos hL₁))).mpr hentry₀.2.1
    simpa only [entryJ, mul_inv, inv_inv, div_eq_mul_inv, mul_comm] using hbound
  have hpost_lower (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (ht : entryS0 L ≤ flowTime L β) : 1 / 2 ≤ (β : ℝ) := by
    have horder := (hstrict.le_iff_le (hI β₀ hβ₀) (hI β hβ)).mp (ht₀.trans_le ht)
    exact hβ₀low.trans horder
  have hpost_recip (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (ht : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) :
      flowTime L β ≤ (flowLambda L β)⁻¹ ∧
      A * Real.log (flowLambda L β)⁻¹ ≤ flowTime L β - entryS0 L / 2 := by
    obtain ⟨hlow, hhigh⟩ := hNr L hNrL T history β₀ hβ₀ ht₀ β hβ ht hT
    have hδ := history.1.2.1
    have hΔ := sub_nonneg.mpr ht
    have hcoef_low : 1 ≤ 21 / 2 - δ := by linarith only [hδ]
    have hcoef_high : 21 / 2 + δ ≤ 11 := by linarith only [hδ]
    have hpos := hlambda β hβ (hpost_lower β hβ ht)
    refine ⟨?_, history_log_lookback hA (div_pos hD hc₀) hAB hlogB ht (inv_pos.mpr hpos) ?_⟩
    · linarith only [hlow, hrecip₀_low, mul_le_mul_of_nonneg_right hcoef_low hΔ]
    · linarith only [hhigh, hrecip₀_high, mul_le_mul_of_nonneg_right hcoef_high hΔ]
  constructor
  · intro βt hβt ht hT
    obtain ⟨hr, hw⟩ := hpost_recip βt hβt ht hT
    have hnlog : 0 ≤ Real.log (flowLambda L βt)⁻¹ :=
      Real.log_nonneg (hentry_one.trans (ht.trans hr))
    have hWlog := (mul_le_mul_of_nonneg_right hWA hnlog).trans hw
    let s := flowTime L βt - W * Real.log (1 / flowLambda L βt)
    have hs : entryS0 L / 2 ≤ s := by
      dsimp only [s]
      rw [one_div]
      linarith only [hWlog]
    have hst : s ≤ flowTime L βt := by
      simpa only [s, one_div, sub_le_self_iff] using mul_nonneg hW hnlog
    obtain ⟨βs, hβs, hts⟩ := htime_exists s (by linarith only [hs, hentry_one])
    have horder := (hstrict.le_iff_le (hI βs hβs) (hI βt hβt)).mp (hts.trans_le hst)
    exact ⟨βs, horder, hs.trans_eq hts.symm, hts⟩
  · intro β hβ hhalf hT
    by_cases ht : flowTime L β ≤ entryS0 L
    · have hentry := history.2 β hβ hhalf ht
      refine ⟨hentry.2.2.2.1, hentry.2.2.2.2.1.trans (by norm_num), ?_⟩
      rw [one_div]
      exact ht.trans (hrecip_entry β (hlambda β hβ hentry.2.2.2.1) hentry.2.2.1)
    have ht := le_of_not_ge ht
    have horder := (hstrict.le_iff_le (hI β₀ hβ₀) (hI β hβ)).mp (ht₀.trans_le ht)
    refine ⟨hpost_lower β hβ ht, ?_, by simpa only [one_div] using (hpost_recip β hβ ht hT).1⟩
    have hspeed (x : ℝ) (hx : x ∈ Icc (β₀ : ℝ) β) :
        c * Real.exp (flowTime L x / 2) ≤ flowG L x * chiReal L x := by
      have hxpos : 0 < x := by linarith only [hβ₀low, hx.1]
      have hxI : x ∈ I := ⟨hxpos.le, (ENNReal.ofReal_le_ofReal hx.2).trans_lt (hI β hβ).2⟩
      have hxt := ht₀.symm.trans_le (hstrict.monotoneOn (hI β₀ hβ₀) hxI hx.1)
      have hxT := (hstrict.monotoneOn hxI (hI β hβ) hx.2).trans hT
      have hxsub : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := hxI.2
      have hcast := Real.coe_toNNReal x hxpos.le
      have hr := hpost_recip x.toNNReal hxsub (by simpa only [hcast] using hxt)
        (by simpa only [hcast] using hxT)
      simp only [hcast] at hr
      have hlpos := flowLambda_pos hL₁ hxpos hxI.2
      have hrcp : 1 ≤ (flowLambda L x)⁻¹ := hentry_one.trans (hxt.trans hr.1)
      have hnlog := Real.log_nonneg hrcp
      have h2log := (mul_le_mul_of_nonneg_right h2A hnlog).trans hr.2
      have hexp : (flowLambda L x)⁻¹ ≤ Real.exp (flowTime L x / 2) :=
        (Real.log_le_iff_le_exp (inv_pos.mpr hlpos)).mp (by linarith only [h2log, hentry_one])
      have hl_exp : (Real.exp (flowTime L x / 2))⁻¹ ≤ flowLambda L x := by
        simpa only [inv_inv] using (inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr hlpos)).mpr hexp
      have hl_pow : flowLambda L x ≤ flowLambda L x ^ (0.287 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hlpos ((one_le_inv₀ hlpos).mp hrcp)
            (show (0.287 : ℝ) ≤ 1 by norm_num)
      have hg := (hNg L hNgL T history β₀ hβ₀ ht₀ x.toNNReal hxsub
        (by simpa only [hcast] using hxt) (by simpa only [hcast] using hxT)).2.2
      simp only [hcast] at hg
      have hG : c * (Real.exp (flowTime L x / 2))⁻¹ ≤ flowG L x :=
        (mul_le_mul_of_nonneg_left (hl_exp.trans hl_pow) hc.le).trans hg
      calc
        c * Real.exp (flowTime L x / 2) =
            c * (Real.exp (flowTime L x / 2))⁻¹ * chiReal L x := by
          have hχ : chiReal L x = Real.exp (flowTime L x / 2) * Real.exp (flowTime L x / 2) := by
            rw [← Real.exp_add, add_halves, exp_flowTime hxI.2]
          rw [hχ]
          field_simp
        _ ≤ flowG L x * chiReal L x := mul_le_mul_of_nonneg_right hG (chiReal_pos hxI.2).le
    have hderiv (x : ℝ) (hx : x ∈ Icc (β₀ : ℝ) β) :
        HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
      have hxpos : 0 < x := by linarith only [hβ₀low, hx.1]
      have hxsub := (ENNReal.ofReal_le_ofReal hx.2).trans_lt (hI β hβ).2
      have hd := derivWithin_flowTime hxpos.le hxsub
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hxpos)] at hd
      have hpos := (mul_pos hc (Real.exp_pos _)).trans_le (hspeed x hx)
      rw [← hd]
      exact (differentiableAt_of_deriv_ne_zero (hd.trans_ne hpos.ne')).hasDerivAt
    have hinc := history_intensity_increment horder hc hderiv hspeed
    rw [ht₀, neg_div, Real.exp_neg] at hinc
    have htail : (2 / c) * (Real.exp (entryS0 L / 2))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith only [hexp₀, show 4 / c = 2 * (2 / c) by ring]
    linarith only [hβ₀high, hinc, htail]

end Z6

end
