module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Spatial.SpatialMomentsExitClosureAux
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Crude spatial moment closure -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Small windows give both a bounded relative error and a small delayed coefficient. -/
private theorem closure_window_tolerance {A Cw : ℝ} {n k : ℕ} (hn : 1 ≤ n) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ η →
      d ≤ 1 / 2 ∧ 10 * ((n : ℝ) + k) * d ≤ 1 / 4 ∧
        Cw * d * Real.log (1 / d) ≤ 1 / 2 ∧ A * d ^ (0.139 : ℝ) ≤ 1 / 4 := by
  have hlog : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  have hpow : Tendsto (fun d : ℝ => A * d ^ (0.139 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (0.139 : ℝ) (Or.inr (by norm_num))).tendsto
    simpa only [Real.zero_rpow (by norm_num : (0.139 : ℝ) ≠ 0), mul_zero] using
      (h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul A
  let r := 10 * ((n : ℝ) + k)
  have hr : 0 < r := by
    dsimp only [r]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hgood : ∀ᶠ d : ℝ in 𝓝[>] 0,
      d ≤ 1 / 2 ∧ r * d ≤ 1 / 4 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 2 ∧
        A * d ^ (0.139 : ℝ) ≤ 1 / 4 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hr),
      hlog.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), hpow.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
      with d hd hd' he hA
    exact ⟨hd.2.le, (le_div_iff₀' hr).mp hd'.2.le, he, hA⟩
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hgood
  exact ⟨η, hη, fun d hd hde => hs ⟨hd, hde⟩⟩

private theorem closure_lambda_small {Ct η d t : ℝ} (hCt : 0 < Ct) (hη : 0 < η)
    (hd : 0 < d) (ht₀ : Ct / η ≤ t) (ht : t ≤ Ct / d) :
    d ≤ η := by
  apply (mul_le_mul_iff_right₀ (div_pos hCt hη)).mp
  rw [div_mul_cancel₀ _ hη.ne']
  exact (le_div_iff₀ hd).mp (ht₀.trans ht)

private theorem closure_delay_factor {n k : ℕ} (hn : 1 ≤ n)
    {Q c d Gt Gs Xt Xs : ℝ} (hQ : 0 ≤ Q) (hc : 0 < c)
    (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (hGt : 0 < Gt) (hXt : 0 < Xt)
    (hXs : 0 < Xs) (hGcmp : Gt / 2 ≤ Gs) (hXcmp : Xs ≤ Xt * (2 * d))
    (hG : c * d ^ (0.287 : ℝ) ≤ Gt)
    (hsmall : (Q * (2 : ℝ) ^ k * 2 / (c / 2) ^ 3) * d ^ (0.139 : ℝ) ≤ 1 / 4) :
    Q * (Xs ^ n / Gs ^ k) / Gs ^ 3 ≤ 1 / 4 * (Xt ^ n / Gt ^ k) := by
  have hGs : 0 < Gs := (half_pos hGt).trans_le hGcmp
  have hXp : (Xs / Xt) ^ n ≤ 2 * d := by
    calc
      _ ≤ (2 * d) ^ n := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hXt).mpr
        (by simpa only [mul_comm] using hXcmp)) _
      _ ≤ (2 * d) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) hn
      _ = _ := pow_one _
  have hGp : (Gt / Gs) ^ k ≤ (2 : ℝ) ^ k := by
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hGs).mpr (by linarith)) _
  have hcGs : c / 2 * d ^ (0.287 : ℝ) ≤ Gs := by linarith
  have hbase : (c / 2) ^ 3 * d ^ (0.861 : ℝ) ≤ Gs ^ 3 := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ c / 2 * d ^ (0.287 : ℝ)) hcGs 3
    rw [mul_pow, ← Real.rpow_natCast (d ^ (0.287 : ℝ)), ← Real.rpow_mul hd.le] at hp
    norm_num at hp ⊢
    exact hp
  have hnum : Q * (2 * d * (2 : ℝ) ^ k) ≤ 1 / 4 * Gs ^ 3 := by
    calc
      _ = ((Q * (2 : ℝ) ^ k * 2 / (c / 2) ^ 3) * d ^ (0.139 : ℝ)) *
          ((c / 2) ^ 3 * d ^ (0.861 : ℝ)) := by
        have he : d ^ (0.139 : ℝ) * d ^ (0.861 : ℝ) = d := by
          rw [← Real.rpow_add hd, show (0.139 : ℝ) + 0.861 = 1 by norm_num, Real.rpow_one]
        calc
          _ = Q * (2 : ℝ) ^ k * 2 * d := by ring
          _ = Q * (2 : ℝ) ^ k * 2 * (d ^ (0.139 : ℝ) * d ^ (0.861 : ℝ)) := by rw [he]
          _ = _ := by field_simp
      _ ≤ _ := mul_le_mul hsmall hbase (by positivity) (by norm_num)
  calc
    _ = (Q * ((Xs / Xt) ^ n * (Gt / Gs) ^ k) / Gs ^ 3) * (Xt ^ n / Gt ^ k) := by
      rw [div_pow, div_pow]
      field_simp
    _ ≤ (Q * (2 * d * (2 : ℝ) ^ k) / Gs ^ 3) * (Xt ^ n / Gt ^ k) := by
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hGs _)).mpr hnum)
      (by positivity)

private theorem closure_hasDerivAt_flowG {L : ℕ} {b : ℝ}
    (hb₀ : 0 < b) (hb : ENNReal.ofReal b < criticalIntensity L) (hG : 0 < flowG L b) :
    HasDerivAt (flowG L) (gRate L b * flowG L b * (flowG L b * chiReal L b)) b := by
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L b ⟨hb₀, hb⟩).differentiableAt
  have hχ' := ((Auxiliary269.analyticOnNhd_chiReal L).deriv b ⟨hb₀, hb⟩).differentiableAt
  have hd : DifferentiableAt ℝ (flowG L) b := by
    apply (hχ'.div (hχ.pow 2) (pow_ne_zero 2 (chiReal_pos hb).ne')).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hb₀] with x hx
    exact flowG_eq_deriv L hx
  have he := (hd.hasDerivAt.log hG.ne').deriv
  have hr : gRate L b = (deriv (flowG L) b / flowG L b) / (flowG L b * chiReal L b) := by
    rw [gRate, timeDeriv_eq _ hb₀.le hb, derivWithin_of_mem_nhds (Ici_mem_nhds hb₀), he]
  have heq : gRate L b * flowG L b * (flowG L b * chiReal L b) = deriv (flowG L) b := by
    rw [hr]
    field_simp [hG.ne', (chiReal_pos hb).ne']
  rw [heq]
  exact hd.hasDerivAt

private theorem closure_hasDerivAt_pow {f : ℝ → ℝ} {x r : ℝ} (k : ℕ)
    (h : HasDerivAt f (r * f x) x) :
    HasDerivAt (fun b => f b ^ k) ((k : ℝ) * r * f x ^ k) x := by
  cases k with
  | zero => simpa using (hasDerivAt_const x (1 : ℝ))
  | succ k =>
    convert h.pow (k + 1) using 1
    rw [Nat.add_sub_cancel, pow_succ]
    ring

private theorem closure_hasDerivAt_scale {X G : ℝ → ℝ} {b v u g : ℝ}
    (n k : ℕ) (hG₀ : 0 < G b)
    (hX : HasDerivAt X ((1 + u) * X b * v) b)
    (hG : HasDerivAt G (g * G b * v) b) :
    HasDerivAt (fun x => X x ^ n / G x ^ k)
      (((n : ℝ) * (1 + u) - (k : ℝ) * g) * (X b ^ n / G b ^ k) * v) b := by
  have hX' : HasDerivAt X (((1 + u) * v) * X b) b := by
    convert hX using 1
    ring
  have hG' : HasDerivAt G ((g * v) * G b) b := by
    convert hG using 1
    ring
  have hGp := pow_ne_zero k hG₀.ne'
  convert (closure_hasDerivAt_pow n hX').div (closure_hasDerivAt_pow k hG') hGp using 1
  field_simp

/-- At a maximum over a closed interval, an available left derivative is nonnegative. -/
private theorem closure_derivative_nonneg {f : ℝ → ℝ} {a x b r : ℝ}
    (hax : a < x) (hxb : x ≤ b) (hmax : IsMaxOn f (Icc a b) x)
    (hd : HasDerivAt f r x) : 0 ≤ r := by
  have hs : segment ℝ x a ⊆ Icc a b := by
    rw [segment_symm, segment_eq_Icc hax.le]
    exact Icc_subset_Icc_right hxb
  have ht := sub_mem_posTangentConeAt_of_segment_subset hs
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt ht
  change (a - x) * r ≤ 0 at h
  exact nonneg_of_mul_nonpos_right h (sub_neg.mpr hax)

set_option linter.unusedVariables false in
/-- The normalized spatial moment closes by the stopped-window delay estimate. -/
theorem crude_spatial_gronwall_closure_of_inputs
    (h_crude_spatial_sigma_recursion : ∀ (n : ℕ) (hn : 2 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (C' : ℕ → ℝ),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        twoPointMoment L β (2 * m) + sigmaMoment L β (2 * m) ≤
          C' m * corrLength L β ^ (2 * m) / flowG L β ^ (m - 1)) →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - Real.log (1 / flowLambda L βt) →
        sigmaMoment L βt (2 * n) ≤ 9 / 4 * twoPointMoment L βt (2 * n) +
          C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1) +
          C * twoPointMoment L βs (2 * n) / flowG L βs ^ 3)
    (h_spatial_moment_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
    timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
      sigmaMoment L β p ∧
    twoPointMoment L β 2 = xiSqReal L β ∧
    sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
    (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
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
    (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (C' : ℕ → ℝ) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        twoPointMoment L β (2 * m) + sigmaMoment L β (2 * m) ≤
          C' m * corrLength L β ^ (2 * m) / flowG L β ^ (m - 1)) →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        flowG L βt ^ (n - 1) * twoPointMoment L βt (2 * n) / corrLength L βt ^ (2 * n) ≤ C ∧
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1) := by
  classical
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, Lwin, window⟩ :=
    h_stopped_scale_window 1 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  by_cases hn₁ : n = 1
  · subst n
    obtain ⟨Lbig, large⟩ := Auxiliary2967.eventually_entry_large (Ct / (1 / 10))
    refine ⟨4, 1 + Lwin + Lbig, ?_⟩
    intro L hL T history _ t ht ht₀ htT
    have hL₁ : 1 ≤ L := by omega
    have hhalf : entryS0 L / 2 ≤ flowTime L t := by
      linarith only [Auxiliary269.one_le_entryS0 hL₁, ht₀]
    obtain ⟨_, win, data⟩ := window L (by omega) T history
    obtain ⟨hb, _, htime, _⟩ := data t ht hhalf htT
    have hb₀ : 0 < (t : ℝ) := by linarith
    have hd := flowLambda_pos hL₁ hb₀ (by simpa using ht)
    have hdsmall := closure_lambda_small hCt (by norm_num : (0 : ℝ) < 1 / 10) hd
      ((large L (by omega)).trans hhalf) htime
    have hu : uRate L t ≤ 1 := by
      have h := (win t ht ht₀ htT).2.1
      linarith only [h, hdsmall, abs_nonneg (gRate L t), abs_nonneg (vRate L t),
        le_abs_self (uRate L t)]
    obtain ⟨_, _, _, _, hM, hσ, _⟩ := h_spatial_moment_flow L hL₁ t (NNReal.coe_pos.mp hb₀) ht 2
    have hξ := Auxiliary92.corrLength_pos hL₁ hb₀ ht
    simp only [mul_one, Nat.sub_self, pow_zero, div_one, one_mul]
    rw [hM, hσ, ← corrLength_sq]
    constructor
    · rw [div_self (pow_ne_zero _ hξ.ne')]
      norm_num
    · nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (corrLength L t))]
  · have hn₂ : 2 ≤ n := by omega
    obtain ⟨Q₀, Lrec, recursion⟩ := h_crude_spatial_sigma_recursion n hn₂ δ M c₀ K K' hc₀ hc₀1 C'
    let k := n - 1
    let Q := |Q₀| + 1
    have hQ : 0 < Q := by dsimp only [Q]; positivity
    have hQ₀ : Q₀ ≤ Q := by dsimp only [Q]; linarith only [le_abs_self Q₀]
    let E := (2 : ℝ) ^ k * |K n|
    let B := E + 4 * Q
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hB : 0 < B := by dsimp only [B]; positivity
    have hEB : E ≤ B := by dsimp only [B]; linarith
    obtain ⟨η, hη, small⟩ := closure_window_tolerance
      (A := Q * (2 : ℝ) ^ k * 2 / (c / 2) ^ 3) (Cw := Cw) (k := k) hn
    obtain ⟨Lbig, large⟩ := Auxiliary2967.eventually_entry_large (Ct / η)
    refine ⟨4 * B + Q, 1 + Lwin + Lrec + Lbig, ?_⟩
    intro L hL T history ih t ht ht₀ htT
    have hL₁ : 1 ≤ L := by omega
    have hentry : entryS0 L / 2 ≤ entryS0 L := by linarith only [Auxiliary269.one_le_entryS0 hL₁]
    obtain ⟨_, win, data⟩ := window L (by omega) T history
    have hlarge := large L (by omega)
    let X := xiSqReal L
    let G := flowG L
    let D (b : ℝ) := X b ^ n / G b ^ k
    let F (b : ℝ) := twoPointMoment L b.toNNReal (2 * n)
    let Y (b : ℝ) := F b / D b
    let speed (b : ℝ) := G b * chiReal L b
    let rate (b : ℝ) := (n : ℝ) * (1 + uRate L b) - (k : ℝ) * gRate L b
    let Sub (b : ℝ≥0) := (b : ℝ≥0∞) < criticalIntensity L
    let Hist (b : ℝ≥0) := Sub b ∧ entryS0 L / 2 ≤ flowTime L b ∧ flowTime L b ≤ T
    let Post (b : ℝ≥0) := Sub b ∧ entryS0 L ≤ flowTime L b ∧ flowTime L b ≤ T
    have toHist (b : ℝ≥0) (hb : Post b) : Hist b := ⟨hb.1, hentry.trans hb.2.1, hb.2.2⟩
    have xi_power (b : ℝ≥0) : corrLength L b ^ (2 * n) = X b ^ n := by
      rw [pow_mul, corrLength_sq]
    have mass (b : ℝ≥0) : F b = twoPointMoment L b (2 * n) := by
      simp only [F, Real.toNNReal_coe]
    have mass_nonneg (b : ℝ≥0) : 0 ≤ F b := by
      rw [mass]
      exact Auxiliary101.moment_nonneg _ _ _
    have facts (b : ℝ≥0) (hb : Hist b) :
        1 / 2 ≤ (b : ℝ) ∧ 0 < G b ∧ 0 < X b ∧
          0 < flowLambda L b ∧ flowLambda L b ≤ η ∧ G b ≤ 2 ∧
          c * flowLambda L b ^ (0.287 : ℝ) ≤ G b := by
      obtain ⟨hb₁, _, htime, hlow, hv, _⟩ := data b hb.1 hb.2.1 hb.2.2
      have hb₀ : 0 < (b : ℝ) := by linarith
      have hd := flowLambda_pos hL₁ hb₀ (by simpa using hb.1)
      have hx : 0 < X b := by
        rw [show X b = xiSqReal L b from rfl, ← corrLength_sq]
        exact sq_pos_of_pos (Auxiliary92.corrLength_pos hL₁ hb₀ hb.1)
      exact ⟨hb₁, (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hlow, hx, hd,
        closure_lambda_small hCt hη hd (hlarge.trans hb.2.1) htime,
        Auxiliary69.flowG_le_two hb.1 hb₁ hv, hlow⟩
    have Dpos (b : ℝ≥0) (hb : Hist b) : 0 < D b := by
      obtain ⟨_, hg, hx, _⟩ := facts b hb
      exact div_pos (pow_pos hx _) (pow_pos hg _)
    have Yformula (b : ℝ≥0) : Y b =
        G b ^ k * twoPointMoment L b (2 * n) / corrLength L b ^ (2 * n) := by
      rw [xi_power, ← mass]
      simp only [Y, D, div_div_eq_mul_div, mul_comm]
    have entry_bound (b : ℝ≥0) (hb : Hist b) (he : flowTime L b ≤ entryS0 L) : Y b ≤ E := by
      obtain ⟨_, hg, hx, _, _, hg₂, _⟩ := facts b hb
      have hm := (history.2 b hb.1 hb.2.1 he).2.2.2.2.2.2.1 n
      rw [xi_power, ← mass] at hm
      rw [Yformula, xi_power, ← mass]
      apply (div_le_iff₀ (pow_pos hx n)).mpr
      calc
        _ ≤ G b ^ k * (|K n| * X b ^ n) :=
          mul_le_mul_of_nonneg_left (hm.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx.le _))) (pow_nonneg hg.le _)
        _ ≤ 2 ^ k * (|K n| * X b ^ n) := by gcongr
        _ = E * X b ^ n := by dsimp only [E]; ring

    -- The recursion becomes an upper bound with delayed coefficient at most one quarter.
    have birth (b : ℝ≥0) (hb : Post b) {H : ℝ} (hH : 0 ≤ H)
        (hprev : ∀ s : ℝ≥0, s ≤ b → Hist s → Y s ≤ H) :
        sigmaMoment L b (2 * n) ≤ 9 / 4 * F b + Q * D b + (1 / 4) * H * D b := by
      obtain ⟨_, hGb, hXb, hd, hdη, _, hlow⟩ := facts b (toHist b hb)
      obtain ⟨hd₂, _, herr, hcoef⟩ := small _ hd hdη
      have wb := win b hb.1 hb.2.1 hb.2.2
      obtain ⟨s, hsb, hshalf, hstime⟩ := wb.2.2.2.2
      have hs : Hist s := by
        have hsSub : Sub s := (ENNReal.coe_le_coe.mpr hsb).trans_lt hb.1
        exact ⟨hsSub, hshalf, (Auxiliary269.time_mono hsb (susceptibility_lt_top hb.1).ne).trans hb.2.2⟩
      obtain ⟨_, hGs, hXs, _⟩ := facts s hs
      have hlen : flowTime L b - flowTime L s ≤ 1 * Real.log (1 / flowLambda L b) := by
        linarith only [hstime]
      have hexp : Real.exp (-(flowTime L b - flowTime L s)) = flowLambda L b := by
        rw [show -(flowTime L b - flowTime L s) = -Real.log (1 / flowLambda L b) by
          linarith only [hstime], Real.exp_neg, Real.exp_log (one_div_pos.mpr hd), one_div, inv_inv]
      obtain ⟨_, hGr, hXr, _⟩ := wb.2.2.2.1 s hsb hlen
      change |G s / G b - 1| ≤ Cw * flowLambda L b * Real.log (1 / flowLambda L b) at hGr
      change |X s / (X b * Real.exp (-(flowTime L b - flowTime L s))) - 1| ≤
        Cw * flowLambda L b * Real.log (1 / flowLambda L b) at hXr
      rw [hexp] at hXr
      have hGr' : G b / 2 ≤ G s := by
        have h := (le_div_iff₀ hGb).mp
          (show 1 / 2 ≤ G s / G b by linarith only [(abs_le.mp hGr).1, herr])
        linarith
      have hXr' : X s ≤ X b * (2 * flowLambda L b) := by
        have h := (div_le_iff₀ (mul_pos hXb hd)).mp
          (show X s / (X b * flowLambda L b) ≤ 2 by linarith only [(abs_le.mp hXr).2, herr])
        nlinarith only [h]
      have hfactor : Q * D s / G s ^ 3 ≤ 1 / 4 * D b :=
        closure_delay_factor hn hQ.le hc hd hd₂ hGb hXb hXs hGr' hXr' hlow hcoef
      have hmass := (div_le_iff₀ (Dpos s hs)).mp (hprev s hsb hs)
      have hdel : Q₀ * F s / G s ^ 3 ≤ (1 / 4) * H * D b := by
        calc
          _ ≤ Q * F s / G s ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ₀ (mass_nonneg s))
              (pow_nonneg hGs.le _)
          _ ≤ Q * (H * D s) / G s ^ 3 := by gcongr
          _ = H * (Q * D s / G s ^ 3) := by ring
          _ ≤ H * (1 / 4 * D b) := mul_le_mul_of_nonneg_left hfactor hH
          _ = _ := by ring
      have hr := recursion L (by omega) T history ih b hb.1 hb.2.1 hb.2.2 s
        (by simpa only [one_mul] using hstime)
      rw [xi_power, ← mass b, ← mass s, mul_div_assoc Q₀ (X b ^ n) (G b ^ k)] at hr
      change sigmaMoment L b (2 * n) ≤ 9 / 4 * F b + Q₀ * D b + Q₀ * F s / G s ^ 3 at hr
      exact hr.trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hQ₀ (Dpos b (toHist b hb)).le)) hdel)

    have xiDeriv (b : ℝ≥0) (hb : Hist b) (hb₀ : 0 < (b : ℝ)) (hGb : 0 < G b) :
        HasDerivAt X ((1 + uRate L b) * X b * speed b) b := by
      have obs := h_spatial_moment_flow L hL₁ b (NNReal.coe_pos.mp hb₀) hb.1 2
      have hd := Auxiliary101.moment_derivative hb₀ hb.1 hGb obs.2.2.1 obs.2.2.2.1
      rw [obs.2.2.2.2.1, obs.2.2.2.2.2.1, show (2 + uRate L b) * xiSqReal L b - xiSqReal L b =
        (1 + uRate L b) * xiSqReal L b by ring] at hd
      apply hd.congr_of_eventuallyEq
      have hcrit : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb.1
      have he := (ENNReal.continuous_ofReal.continuousAt (x := (b : ℝ))).eventually_lt
        continuousAt_const hcrit
      filter_upwards [Ioi_mem_nhds hb₀, he] with x hx hx'
      have eq := (h_spatial_moment_flow L hL₁ x.toNNReal (Real.toNNReal_pos.mpr hx) hx' 2).2.2.2.2.1
      rw [Real.coe_toNNReal _ hx.le] at eq
      exact eq.symm
    have derivs (b : ℝ≥0) (hb : Hist b) :
        HasDerivAt F ((sigmaMoment L b (2 * n) - F b) * speed b) b ∧
          HasDerivAt D (rate b * D b * speed b) b := by
      obtain ⟨hb₁, hGb, _⟩ := facts b hb
      have hb₀ : 0 < (b : ℝ) := by linarith
      have hcrit : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb.1
      have obs := h_spatial_moment_flow L hL₁ b (NNReal.coe_pos.mp hb₀) hb.1 (2 * n)
      exact ⟨by simpa only [mass] using Auxiliary101.moment_derivative hb₀ hb.1 hGb obs.2.2.1 obs.2.2.2.1,
        closure_hasDerivAt_scale n k hGb (xiDeriv b hb hb₀ hGb)
          (closure_hasDerivAt_flowG hb₀ hcrit hGb)⟩
    have damping (b : ℝ≥0) (hb : Post b) : 7 / 4 ≤ rate b := by
      obtain ⟨_, _, _, hd, hdη, _⟩ := facts b (toHist b hb)
      have hscale := (small _ hd hdη).2.1
      have hw := (win b hb.1 hb.2.1 hb.2.2).2.1
      have hu : -(10 * flowLambda L b) ≤ uRate L b := by
        linarith only [hw, abs_nonneg (gRate L b), abs_nonneg (vRate L b), neg_le_abs (uRate L b)]
      have hg : gRate L b ≤ 10 * flowLambda L b := by
        linarith only [hw, abs_nonneg (uRate L b), abs_nonneg (vRate L b), le_abs_self (gRate L b)]
      have hnre : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      dsimp only [rate]
      nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg k), hscale, hnre]

    have htP : Post t := ⟨ht, ht₀, htT⟩
    obtain ⟨a, haβ, hat, hatime⟩ := Auxiliary101.entry_intensity hL₁ ht (facts t (toHist t htP)).1 ht₀
    have hat' : (a : ℝ) ≤ t := NNReal.coe_le_coe.mpr hat
    have haS : Sub a := (ENNReal.coe_le_coe.mpr hat).trans_lt ht
    have haH : Hist a := ⟨haS, hatime ▸ hentry, hatime ▸ ht₀.trans htT⟩
    let I := Icc (a : ℝ) (t : ℝ)
    have nonneg (x : ℝ) (hx : x ∈ I) : 0 ≤ x := a.coe_nonneg.trans hx.1
    have state (x : ℝ) (hx : x ∈ I) : Post x.toNNReal := by
      have he := Real.coe_toNNReal x (nonneg x hx)
      have hax : a ≤ x.toNNReal := NNReal.coe_le_coe.mp (by rw [he]; exact hx.1)
      have hxt : x.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [he]; exact hx.2)
      have hsub : Sub x.toNNReal := (ENNReal.coe_le_coe.mpr hxt).trans_lt ht
      exact ⟨hsub, hatime ▸ Auxiliary269.time_mono hax (susceptibility_lt_top hsub).ne,
        (Auxiliary269.time_mono hxt (susceptibility_lt_top ht).ne).trans htT⟩
    have state_Dpos (x : ℝ) (hx : x ∈ I) : 0 < D x := by
      simpa only [Real.coe_toNNReal x (nonneg x hx)] using
        Dpos x.toNNReal (toHist _ (state x hx))
    have prev {H : ℝ} (hEH : E ≤ H) (hpost : ∀ x ∈ I, Y x ≤ H)
        (s : ℝ≥0) (hst : s ≤ t) (hs : Hist s) : Y s ≤ H := by
      rcases le_total s a with hsa | has
      · have he := Auxiliary269.time_mono hsa (susceptibility_lt_top haS).ne
        exact (entry_bound s hs (he.trans_eq hatime)).trans hEH
      · exact hpost s ⟨NNReal.coe_le_coe.mpr has, NNReal.coe_le_coe.mpr hst⟩
    have hcont : ContinuousOn Y I := by
      intro x hx
      have ⟨hf, hD⟩ := derivs x.toNNReal (toHist _ (state x hx))
      rw [Real.coe_toNNReal x (nonneg x hx)] at hf hD
      exact (hf.continuousAt.div hD.continuousAt (state_Dpos x hx).ne').continuousWithinAt
    have haI : (a : ℝ) ∈ I := left_mem_Icc.mpr hat'
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(a : ℝ), haI⟩ hcont
    let H := Y x
    have hmaxY (y : ℝ) (hy : y ∈ I) : Y y ≤ H := hmax hy

    -- A maximum above the entry and forcing bounds would have a negative left slope.
    have hHB : H ≤ B := by
      by_contra! hBH
      have hEH := hEB.trans hBH.le
      have hH := hB.trans hBH
      have hax : (a : ℝ) < x := by
        refine lt_of_le_of_ne hx.1 ?_
        intro he
        have hle : H ≤ E := by
          change Y x ≤ E
          rw [← he]
          exact entry_bound a haH hatime.le
        exact hBH.not_ge (hle.trans hEB)
      let b := x.toNNReal
      have hbx : (b : ℝ) = x := Real.coe_toNNReal x (nonneg x hx)
      have hb : Post b := state x hx
      have hbH := toHist b hb
      have hbD := Dpos b hbH
      have hF : F b = H * D b := (div_eq_iff hbD.ne').mp
        (show Y b = H by rw [hbx])
      have hsigma := birth b hb hH.le
        (fun s hsb hs => prev hEH hmaxY s
          (hsb.trans (NNReal.coe_le_coe.mp (by rw [hbx]; exact hx.2))) hs)
      have hrate := mul_le_mul_of_nonneg_right (damping b hb) (mul_nonneg hH.le hbD.le)
      have hforcing : 0 < (H / 4 - Q) * D b :=
        mul_pos (by dsimp only [B] at hBH; linarith only [hBH, hE]) hbD
      have hnegative : sigmaMoment L b (2 * n) - F b - H * (rate b * D b) < 0 := by
        rw [hF] at hsigma ⊢
        nlinarith only [hsigma, hrate, hforcing]
      have hspeed : 0 < speed b :=
        mul_pos (facts b hbH).2.1 (chiReal_pos (by simpa using hb.1))
      have hlocal : IsMaxOn (fun y => F y - H * D y) I x := by
        intro y hy
        have hyF := (div_le_iff₀ (state_Dpos y hy)).mp (hmaxY y hy)
        have hxF : F x = H * D x := by simpa only [hbx] using hF
        change F y - H * D y ≤ F x - H * D x
        linarith only [hyF, hxF]
      obtain ⟨hf, hD⟩ := derivs b hbH
      have hdifference := hf.sub (hD.const_mul H)
      have hneg : (sigmaMoment L b (2 * n) - F b) * speed b - H * (rate b * D b * speed b) < 0 := by
        calc
          _ = (sigmaMoment L b (2 * n) - F b - H * (rate b * D b)) * speed b := by ring
          _ < 0 := mul_neg_of_neg_of_pos hnegative hspeed
      rw [hbx] at hdifference hneg
      exact hneg.not_ge (closure_derivative_nonneg hax hx.2 hlocal hdifference)
    have hbound (y : ℝ) (hy : y ∈ I) : Y y ≤ B := (hmaxY y hy).trans hHB
    have htY := hbound t (right_mem_Icc.mpr hat')
    have htD := Dpos t (toHist t htP)
    have htF : F t ≤ B * D t := (div_le_iff₀ htD).mp htY
    have hsigma := birth t htP hB.le (prev hEB hbound)
    constructor
    · rw [← Yformula]
      exact htY.trans (by linarith only [hB, hQ])
    · rw [xi_power, ← mass, mul_div_assoc]
      change F t + sigmaMoment L t (2 * n) ≤ (4 * B + Q) * D t
      have hBD := mul_nonneg hB.le htD.le
      nlinarith only [htF, hsigma, hBD]

end Z6
