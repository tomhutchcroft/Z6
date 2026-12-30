module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

/-!
# Earlier susceptibility for the alternating small-cluster estimate

On the logarithmic window, interpolate the susceptibility and use the derivative of its reciprocal
to control the intensity gap. Then apply the small-seed comparison with the constant test.
-/

public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private theorem seed_threshold {γ : ℝ} (hγ : 0 < γ) (htr : γ ≤ 2e-6) (M Cw : ℝ) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d < η →
      d ^ (1 - γ / 2) ≤ 1 / 2 ∧ M * d ^ (γ / 2) < 1 ∧
        Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  have hp (a : ℝ) (ha : 0 < a) :
      Tendsto (fun d : ℝ => d ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hm : Tendsto (fun d : ℝ => M * d ^ (γ / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hp (γ / 2) (by positivity)).const_mul M
  have hw : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, d ^ (1 - γ / 2) ≤ 1 / 2 ∧ M * d ^ (γ / 2) < 1 ∧
      Cw * d * Real.log (1 / d) ≤ 1 / 2 :=
    ((hp (1 - γ / 2) (by linarith)).eventually (ge_mem_nhds (by norm_num))).and
      ((hm.eventually (gt_mem_nhds zero_lt_one)).and (hw.eventually (ge_mem_nhds (by norm_num))))
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨η, hη, fun d hd he' => hs (show d ∈ Ioo 0 η from ⟨hd, he'⟩)⟩

private theorem seed_interpolate {L : ℕ} {a b r : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b)
    (hG : ∀ x ∈ Icc a b, flowG L b / 2 ≤ flowG L x)
    (hlo : chiReal L a ≤ r * chiReal L b) (hr : r < 1) :
    ∃ y : ℝ≥0, 1 / 2 ≤ (y : ℝ) ∧ (y : ℝ) < b ∧ chiReal L y / chiReal L b = r ∧
      (b - y) * (flowG L b * chiReal L y) ≤ 2 := by
  have hχ := chiReal_pos hb
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < chiReal L x :=
    chiReal_pos ((ENNReal.ofReal_le_ofReal hx.2).trans_lt hb)
  have hder (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (chiReal L) (flowG L x * chiReal L x ^ 2) x := by
    have hx₀ : 0 < x := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ha).trans_le hx.1
    have gx : 0 < flowG L x := (half_pos hg).trans_le (hG x hx)
    have he : deriv (chiReal L) x = flowG L x * chiReal L x ^ 2 := by
      rw [flowG_eq_deriv _ hx₀, div_mul_cancel₀ _ (pow_ne_zero _ (hpos x hx).ne')]
    rw [← he]
    exact (differentiableAt_of_deriv_ne_zero
      (he.trans_ne (mul_pos gx (pow_pos (hpos x hx) _)).ne')).hasDerivAt
  have hlt := mul_lt_of_lt_one_left hχ hr
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hab
    (show ContinuousOn (chiReal L) (Icc a b) from
      fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (show r * chiReal L b ∈ Icc (chiReal L a) (chiReal L b) from ⟨hlo, hlt.le⟩)
  have hyb : y < b := hy.2.lt_of_ne (fun e => (he.trans_lt hlt).ne (congrArg _ e))
  have hy₁ := ha.trans hy.1
  refine ⟨⟨y, (by linarith only [hy₁])⟩, hy₁, hyb, (div_eq_iff hχ.ne').mpr he, ?_⟩
  change (b - y) * (flowG L b * chiReal L y) ≤ 2
  have hsub : Icc y b ⊆ Icc a b := Icc_subset_Icc_left hy.1
  have hinv (x : ℝ) (hx : x ∈ Icc y b) :
      HasDerivAt (fun t => (chiReal L t)⁻¹) (-flowG L x) x := by
    have hxχ := hpos x (hsub hx)
    convert (hder x (hsub hx)).fun_inv hxχ.ne' using 1
    field_simp
  obtain ⟨u, hu, hm⟩ := exists_hasDerivAt_eq_slope (fun t => (chiReal L t)⁻¹)
    (fun t => -flowG L t) hyb (fun x hx => (hinv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hinv x (Ioo_subset_Icc_self hx))
  have hΔ := sub_pos.mpr hyb
  have hmean := (eq_div_iff hΔ.ne').mp hm
  have hχy := hpos y hy
  have hhalf := hG u (hsub (Ioo_subset_Icc_self hu))
  have hbound : (b - y) * flowG L b ≤ 2 / chiReal L y := by
    rw [div_eq_mul_inv]
    linarith only [hmean, inv_pos.mpr hχ, mul_le_mul_of_nonneg_left hhalf hΔ.le]
  rw [← mul_assoc]
  exact (le_div_iff₀ hχy).mp hbound

private theorem seed_sqrt {L : ℕ} {b y d γ : ℝ}
    (hb : ENNReal.ofReal b < criticalIntensity L) (hg : 0 < flowG L b) (hd : 0 < d)
    (he : chiReal L y / chiReal L b = flowB L b * d ^ (γ / 2)) :
    Real.sqrt (d ^ γ * zetaReal L b) = flowG L b * chiReal L y := by
  have hχ := chiReal_pos hb
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb)
  have hpow : Real.sqrt (d ^ γ) = d ^ (γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
    ring_nf
  rw [Real.sqrt_mul (Real.rpow_pos_of_pos hd γ).le, hpow,
    (div_eq_iff hχ.ne').mp he, flowB, flowV, Real.sqrt_div hz.le, Real.sqrt_sq hχ.le]
  field_simp

private theorem seed_cutoff {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (t : ℝ) :
    volumeBiased L β (fun A => if normalizedVolume L β A < t then 1 else 0) ≤
    volumeBiased L β (fun A =>
      if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal (t * zetaReal L β) then 1 else 0) := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb)
  unfold volumeBiased
  refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  apply mul_le_mul_right
  by_cases h : normalizedVolume L β (cluster ω 0) < t
  · have hcard := ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hz).mp h).le
    rw [ENNReal.ofReal_toReal hω] at hcard
    rw [ite_eq_left h, ite_eq_left hcard]
  · rw [ite_eq_right h]
    exact zero_le

private theorem seed_prob {L : ℕ} {β y : ℝ≥0} {D C t : ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hy : y < β) (hC : 0 < C) (hD : D ≤ C)
    (hseed : volumeBiased L β (fun A =>
      if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal (t * zetaReal L β) then 1 else 0) ≤
      ENNReal.ofReal D * (susceptibility L y / susceptibility L β) *
        volumeBiased L y (fun _ => 1) ^ (1 - 1 / (2 : ℝ))) :
    volumeBiased L β (fun A => if normalizedVolume L β A < t then 1 else 0) ≤
      ENNReal.ofReal (C * chiReal L y / chiReal L β) := by
  have hy' : (y : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_lt_coe.mpr hy).trans hβ
  have hone : volumeBiased L y (fun _ => 1) = 1 := by
    simp only [volumeBiased, mul_one]
    exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L y)).ne'
      (susceptibility_lt_top hy').ne
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  refine (seed_cutoff hβ t).trans (hseed.trans ?_)
  rw [hone, ENNReal.one_rpow, mul_one, mul_div_assoc C, ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_div_of_pos hχ, chiReal_coe, chiReal_coe,
    ENNReal.ofReal_toReal (susceptibility_lt_top hy').ne,
    ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hD) _

/-- The left endpoint of the unit logarithmic window has susceptibility
ratio d. Throughout that window G stays above half its terminal value. -/
private theorem seed_window {L : ℕ} {s b : ℝ≥0} {d Cw : ℝ}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hs : s ≤ b)
    (ht : flowTime L s = flowTime L b - 1 * Real.log (1 / d))
    (hd : 0 < d) (hg : 0 < flowG L b) (hw : Cw * d * Real.log (1 / d) ≤ 1 / 2)
    (hrel : ∀ x : ℝ≥0, x ≤ b →
      flowTime L b - flowTime L x ≤ 1 * Real.log (1 / d) →
        |flowG L x / flowG L b - 1| ≤ Cw * d * Real.log (1 / d)) :
    chiReal L s = d * chiReal L b ∧
      ∀ x ∈ Icc (s : ℝ) (b : ℝ), flowG L b / 2 ≤ flowG L x := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hs' := (ENNReal.coe_le_coe.mpr hs).trans_lt hb
  have hsc : ENNReal.ofReal (s : ℝ) < criticalIntensity L := by simpa using hs'
  constructor
  · rw [← exp_flowTime hsc, ht, one_mul, one_div, Real.log_inv,
      sub_neg_eq_add, Real.exp_add, Real.exp_log hd, exp_flowTime hb', mul_comm]
  intro x hx
  have hx₀ : 0 ≤ x := s.coe_nonneg.trans hx.1
  have hxb : x.toNNReal ≤ b := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal x hx₀]; exact hx.2)
  have hm : flowTime L s ≤ flowTime L x := by
    refine Real.log_le_log (chiReal_pos hsc) ?_
    exact ENNReal.toReal_mono (susceptibility_lt_top
      ((ENNReal.coe_le_coe.mpr hxb).trans_lt hb)).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hx.1))
  have hxw : flowTime L b - flowTime L x.toNNReal ≤ 1 * Real.log (1 / d) := by
    rw [Real.coe_toNNReal x hx₀]
    linarith only [hm, ht]
  have hratio := (abs_le.mp ((hrel _ hxb hxw).trans hw)).1
  rw [Real.coe_toNNReal x hx₀] at hratio
  have h : 1 / 2 ≤ flowG L x / flowG L b := by linarith only [hratio]
  simpa only [one_div, inv_mul_eq_div] using (le_div_iff₀ hg).mp h

set_option linter.unusedVariables false in
/-- The earlier intensity is chosen by its susceptibility. -/
theorem alternating_small_seed_scale_of_inputs
    (h_small_seed_intensity_and_likelihood : ∀ (C₀ : ℝ),
      (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
        1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        (βx : ℝ≥0∞) < criticalIntensity L →
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A =>
            if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
        1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
        ∀ next : List (Bond × Bool) → Option Bond,
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let cap := ⌊R⌋₊ + 1
        let N := rangeCount L * cap
        (∀ ω m e, next (run ω m) = some e →
          e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
            (∀ x ∈ e.1, x ∉ U) ∧
            ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
        (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
        (∀ ω, next (run ω N) = none) →
        (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
          (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
        let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
        let ratio := fun T : List (Bond × Bool) =>
          (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ((clusterOff U ω u).encard : ℝ≥0∞) *
            ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
          ENNReal.ofReal C * offMoment L βy U 1 u)
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (γ : ℝ) (hγ : 0 < γ) (htr : γ ≤ 2e-6)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let p := volumeBiased L β (fun A =>
          if normalizedVolume L β A < lam ^ γ then 1 else 0)
        ∃ βy : ℝ≥0, βy < β ∧
          chiReal L βy / chiReal L β = flowB L β * lam ^ (γ / 2) ∧
          ((β : ℝ) - βy) * Real.sqrt (lam ^ γ * zetaReal L β) ≤ 2 ∧
          p ≤ ENNReal.ofReal (C * chiReal L βy / chiReal L β) ∧
          C * chiReal L βy / chiReal L β ≤ C * M * lam ^ (γ / 2) := by
  obtain ⟨D, hseed⟩ := (h_small_seed_intensity_and_likelihood 2).1 2 (by norm_num)
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, N, hwin⟩ :=
    h_stopped_scale_window 1 1 zero_le_one zero_lt_one δ M c₀ K K' hc₀ hc₁
  obtain ⟨η, hη, hsmall⟩ := seed_threshold hγ htr M Cw
  obtain ⟨N', hN'⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (Ct / η))
  let C := max 1 D
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, max 1 (max N N'), ?_⟩
  intro L hL T hist β hβ ht hT
  obtain ⟨hL1, hL'⟩ := max_le_iff.mp hL
  obtain ⟨hN, hN''⟩ := max_le_iff.mp hL'
  obtain ⟨_, hlocal, hscale⟩ := hwin L hN T hist
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have ht₀ : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)).trans ht
  obtain ⟨hb₁, hb₂, htime, hGlo, hV, _⟩ := hscale β hβ ht₀ hT
  let d := flowLambda L β
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [hb₁]) hb
  have hg : 0 < flowG L β := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hGlo
  -- The lower bound on entry time forces d to be uniformly small.
  have hdη : d < η := by
    have ht' : Ct / η < flowTime L β := by
      have hlog := hN' L hN''
      rw [entryS0_eq] at ht
      nlinarith only [ht, hlog, sq_nonneg (Real.log (rangeCount L)), div_pos hCt hη]
    exact lt_of_mul_lt_mul_left ((div_lt_div_iff₀ hη hd).mp (ht'.trans_le htime)) hCt.le
  obtain ⟨hpow, hMpow, hw⟩ := hsmall d hd hdη
  have hB : flowB L β ≤ M :=
    (hist.1.2.2.2 β β.coe_nonneg hb ht₀ hT).2.2.2.2
  have hB₀ : 1 / 2 ≤ flowB L β := by
    apply hb₁.trans
    apply (le_div_iff₀ hg).mpr
    apply (Real.le_sqrt (mul_nonneg β.coe_nonneg hg.le) (flowV_pos hb).le).mpr
    rwa [mul_pow]
  let r := flowB L β * d ^ (γ / 2)
  have hp := (Real.rpow_pos_of_pos hd (γ / 2)).le
  have hrM : r ≤ M * d ^ (γ / 2) := mul_le_mul_of_nonneg_right hB hp
  have hdr : d ≤ r := by
    calc
      d = d ^ (1 - γ / 2) * d ^ (γ / 2) := by
        rw [← Real.rpow_add hd, sub_add_cancel, Real.rpow_one]
      _ ≤ r := mul_le_mul_of_nonneg_right (hpow.trans hB₀) hp
  obtain ⟨_, _, _, hrel, s, hs, hs₀, hst⟩ := hlocal β hβ ht hT
  obtain ⟨hsχ, hG⟩ := seed_window hβ hs hst hd hg hw
    (fun x hx hgap => (hrel x hx hgap).2.1)
  have hsT : flowTime L s ≤ T := by
    have hs' : ENNReal.ofReal (s : ℝ) < criticalIntensity L := by
      simpa using (ENNReal.coe_le_coe.mpr hs).trans_lt hβ
    apply le_trans _ hT
    apply Real.log_le_log (chiReal_pos hs')
    rw [chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top hβ).ne (susceptibility_mono L hs)
  have hs₁ := (hscale s ((ENNReal.coe_le_coe.mpr hs).trans_lt hβ) hs₀ hsT).1
  have hlo := hsχ.trans_le (mul_le_mul_of_nonneg_right hdr (chiReal_pos hb).le)
  obtain ⟨y, hy₁, hy, he, hgap⟩ := seed_interpolate hs₁ (NNReal.coe_le_coe.mpr hs)
    hb hg hG hlo (hrM.trans_lt hMpow)
  have hyβ : y < β := NNReal.coe_lt_coe.mp hy
  have hsqrt : ((β : ℝ) - y) * Real.sqrt (d ^ γ * zetaReal L β) ≤ 2 := by
    rw [seed_sqrt hb hg hd he]
    exact hgap
  refine ⟨y, hyβ, he, hsqrt, ?_, ?_⟩
  · have hz := zero_lt_one.trans_le (one_le_zetaReal hb)
    have hR := (mul_pos (Real.rpow_pos_of_pos hd γ) hz).le
    exact seed_prob hβ hyβ hC (le_max_right 1 D)
      (hseed L hL1 y β _ hy₁ hyβ hb₂ hR hsqrt hβ (fun _ => 1) (fun _ => le_rfl))
  · rw [mul_div_assoc, he, mul_assoc]
    exact mul_le_mul_of_nonneg_left hrM hC.le

end Z6

end
