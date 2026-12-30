module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
public import Z6.Defs.Sec9
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Bridge.Moments

/-!
# Critical truncated cluster mean and tail upper bounds

Conditional on the truncated intensity derivative bound and the three-amplitude intensity
asymptotics. The mean is integrated against Gronwall's inequality from the intensity `βc - 1/√m`
to `βc`, where it is bounded by the susceptibility; the tail follows by Markov.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

namespace CriticalTruncatedClusterMeanAndTailUpperBounds

/-- Gronwall-type bound for a nonnegative function with logarithmic derivative control. -/
theorem gronwall_aux {f : ℝ → ℝ} {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ x⁻¹ * s * f x) :
    f b ≤ f a * Real.exp (s * (Real.log b - Real.log a)) := by
  set g : ℝ → ℝ := fun x => f x * Real.exp (-s * Real.log x) with hg
  have hder : ∀ x ∈ Set.Icc a b, HasDerivAt g (deriv f x * Real.exp (-s * Real.log x) +
      f x * (Real.exp (-s * Real.log x) * (-s * x⁻¹))) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 := (hf x hx).1.hasDerivAt
    have h2 : HasDerivAt (fun x => Real.exp (-s * Real.log x))
        (Real.exp (-s * Real.log x) * (-s * x⁻¹)) x := by
      have := ((Real.hasDerivAt_log hx0.ne').const_mul (-s)).exp
      simpa [mul_comm] using this
    exact h1.mul h2
  have hanti : AntitoneOn g (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hder x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
      rw [(hder x hx').deriv]
      have he := Real.exp_pos (-s * Real.log x)
      have hle := (le_abs_self _).trans (hf x hx').2
      have : deriv f x * Real.exp (-s * Real.log x) +
          f x * (Real.exp (-s * Real.log x) * (-s * x⁻¹)) =
          Real.exp (-s * Real.log x) * (deriv f x - x⁻¹ * s * f x) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  have hgb : g b ≤ g a := hanti ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only [hg] at hgb
  have hpos := Real.exp_pos (s * Real.log b)
  calc f b = f b * Real.exp (-s * Real.log b) * Real.exp (s * Real.log b) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ f a * Real.exp (-s * Real.log a) * Real.exp (s * Real.log b) :=
        mul_le_mul_of_nonneg_right hgb hpos.le
    _ = f a * Real.exp (s * (Real.log b - Real.log a)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem measurable_trunc (m : ℕ) :
    Measurable fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ) :=
  (measurable_from_top (f := fun e : ℕ∞ => ((min e (m : ℕ∞)).toNat : ℝ))).comp
    (measurable_encard.comp (Bridge.measurable_cluster 0))

theorem trunc_le (m : ℕ) (ω : Bond → Bool) :
    ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ) ≤ m := by
  generalize (cluster ω 0).encard = e
  induction e using ENat.recTopCoe with
  | top => simp
  | coe n => simp [min_def]; split_ifs <;> simp_all

theorem trunc_nonneg (m : ℕ) (ω : Bond → Bool) :
    0 ≤ ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ) := Nat.cast_nonneg _

theorem integrable_trunc (L : ℕ) (β : ℝ≥0) (m : ℕ) :
    Integrable (fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ))
      (percolationMeasure L β) :=
  Integrable.of_bound (measurable_trunc m).aestronglyMeasurable m
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (trunc_nonneg m ω)]; exact trunc_le m ω)

/-- The truncated mean is at most the susceptibility below the critical intensity. -/
theorem trunc_mean_le_chi (L m : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ) ∂percolationMeasure L β ≤
      chiReal L β := by
  have hmeas : Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)
  have hfin : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β ≠ ⊤ :=
    (susceptibility_lt_top hβ).ne
  have hae := ae_lt_top hmeas hfin
  rw [chiReal_coe]
  unfold susceptibility
  rw [← integral_toReal hmeas.aemeasurable hae]
  apply integral_mono_ae (integrable_trunc L β m)
    (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin)
  filter_upwards [hae] with ω hω
  generalize (cluster ω 0).encard = e at hω ⊢
  induction e using ENat.recTopCoe with
  | top => simp at hω
  | coe n => simp [min_def]; split_ifs <;> simp_all; omega

/-- Markov for the truncated variable. -/
theorem tail_le_of_mean (L : ℕ) (β : ℝ≥0) (m : ℕ) (hm : 0 < m) (K : ℝ)
    (hK : ∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ) ∂percolationMeasure L β ≤ K) :
    percolationMeasure L β {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
      ENNReal.ofReal (K / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmeas : Measurable fun ω : Bond → Bool =>
      ENNReal.ofReal ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ) :=
    ENNReal.measurable_ofReal.comp (measurable_trunc m)
  have h1 := mul_meas_ge_le_lintegral hmeas (ENNReal.ofReal m) (μ := percolationMeasure L β)
  have hsub : {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ⊆
      {ω | ENNReal.ofReal m ≤ ENNReal.ofReal ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)} := by
    intro ω hω
    have : min (cluster ω 0).encard (m : ℕ∞) = m := min_eq_right hω
    show ENNReal.ofReal m ≤ _
    rw [this]
    simp
  have h2 : ENNReal.ofReal m * percolationMeasure L β {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
      ENNReal.ofReal K := by
    refine (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_trunc L β m)
      (Filter.Eventually.of_forall (trunc_nonneg m))]
    exact ENNReal.ofReal_le_ofReal hK
  rw [ENNReal.ofReal_div_of_pos hmR]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hmR).ne') (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm]; exact h2

end CriticalTruncatedClusterMeanAndTailUpperBounds

set_option linter.unusedVariables false in
/-- Conditional on the two statements taken as hypotheses. -/
theorem critical_truncated_cluster_mean_and_tail_upper_bounds_alt_of_inputs
    (h_truncated_cluster_size_intensity_derivative_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (β : ℝ≥0) (hβ : 0 < β)
        (hβc : (β : ℝ≥0∞) ≤ criticalIntensity L),
        let X := fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
        let mean := fun b : ℝ => ∫ ω, X ω ∂percolationMeasure L b.toNNReal
        DifferentiableAt ℝ mean (β : ℝ) ∧
        |deriv mean (β : ℝ)| ≤ (β : ℝ)⁻¹ * Real.sqrt m * mean β)
    (h_three_amplitude_intensity_asymptotics :
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
        ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
          let F := 𝓝[<] βc
          let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
          (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
          Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
          (fun β : ℝ≥0 => flowG L β) ~[F]
            (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
          (fun β : ℝ≥0 => flowV L β) ~[F]
            (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
          (fun β : ℝ≥0 => flowS L β) ~[F]
            (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
          (fun β : ℝ≥0 => chiReal L β) ~[F]
            (fun β => |Real.log (ε β)| ^ (2 / 7 : ℝ) / (cG * ε β)) ∧
          (fun β : ℝ≥0 => zetaReal L β) ~[F] (fun β => cV / (cG ^ 2 * (ε β) ^ 2)) ∧
          (fun β : ℝ≥0 => corrLength L β) ~[F]
            (fun β => Real.sqrt (cS / cG) * (ε β) ^ (-(1 / 2) : ℝ) *
              |Real.log (ε β)| ^ (5 / 42 : ℝ))) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
        let ell := (Real.log m / 2) ^ (2 / 7 : ℝ)
        (∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
            ∂percolationMeasure L βc) ≤ C * Real.sqrt m * ell ∧
        percolationMeasure L βc {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * ell / Real.sqrt m) := by
  obtain ⟨L₀, hL₀, hamp⟩ := h_three_amplitude_intensity_asymptotics
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨βc, hβcL, hβc0, cG, cV, cS, hcG, hcV, hcS, hrest⟩ := hamp L hL
  dsimp only at hrest
  obtain ⟨-, -, -, -, -, hchi, -, -⟩ := hrest
  refine ⟨βc, hβcL, hβc0, ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hL
  obtain ⟨c, hc⟩ := hchi.isBigO.bound
  obtain ⟨l, hl, hsub⟩ :=
    (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ≥0) < βc from hβc0)).1 hc
  have hlβ : l < βc := hl
  have hβcR : (0 : ℝ) < βc := by exact_mod_cast hβc0
  have hlR : (l : ℝ) < βc := by exact_mod_cast hlβ
  set g0 : ℝ := min ((βc : ℝ) - l) ((βc : ℝ) / 2) with hg0def
  have hg0 : 0 < g0 := lt_min (by linarith) (by linarith)
  have hg0a : g0 ≤ (βc : ℝ) - l := min_le_left _ _
  have hg0b : g0 ≤ (βc : ℝ) / 2 := min_le_right _ _
  set E : ℝ := Real.exp (2 / (βc : ℝ)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨(|c| + 1) * E / cG, by positivity, max 2 (⌈1 / g0 ^ 2⌉₊ + 1), le_max_left _ _, ?_⟩
  intro m hm
  dsimp only
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hm3 : ⌈1 / g0 ^ 2⌉₊ + 1 ≤ m := (le_max_right _ _).trans hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < m := by linarith
  have hmg : 1 / g0 ^ 2 < (m : ℝ) := by
    have h1 : (⌈1 / g0 ^ 2⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm3
    have := Nat.le_ceil (1 / g0 ^ 2)
    linarith
  set s : ℝ := Real.sqrt m with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hmpos
  have hs2 : s ^ 2 = m := Real.sq_sqrt hmpos.le
  have hsg : 1 / s < g0 := by
    have h1 : 1 < (m : ℝ) * g0 ^ 2 := by
      have := (div_lt_iff₀ (pow_pos hg0 2)).1 hmg
      exact this
    have h2 : (1 / s) ^ 2 < g0 ^ 2 := by
      rw [div_pow, hs2, one_pow, div_lt_iff₀ hmpos]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hg0.le h2
  have hs1 : 0 < 1 / s := by positivity
  set a : ℝ := (βc : ℝ) - 1 / s with hadef
  have ha_ge : (βc : ℝ) / 2 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < βc := by linarith
  set βm : ℝ≥0 := a.toNNReal with hβmdef
  have hβm : (βm : ℝ) = a := Real.coe_toNNReal _ ha_pos.le
  have hβm_lt : βm < βc := by exact_mod_cast (hβm.symm ▸ ha_lt : (βm : ℝ) < βc)
  have hβm_gt : l < βm := by
    have : (l : ℝ) < βm := by rw [hβm]; linarith
    exact_mod_cast this
  have hεm : (βc : ℝ) - (βm : ℝ) = 1 / s := by rw [hβm, hadef]; ring
  have hcm : ‖chiReal L (βm : ℝ)‖ ≤ c * ‖|Real.log ((βc : ℝ) - βm)| ^ (2 / 7 : ℝ) /
      (cG * ((βc : ℝ) - βm))‖ := hsub ⟨hβm_gt, hβm_lt⟩
  have hlog : |Real.log (1 / s)| = Real.log m / 2 := by
    rw [one_div, Real.log_inv, abs_neg, hsdef, Real.log_sqrt hmpos.le,
      abs_of_nonneg]
    have : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    linarith
  set ell : ℝ := (Real.log m / 2) ^ (2 / 7 : ℝ) with helldef
  have hellnn : 0 ≤ ell := Real.rpow_nonneg (by rw [← hlog]; exact abs_nonneg _) _
  have hvm : ‖|Real.log ((βc : ℝ) - βm)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - βm))‖ =
      ell * s / cG := by
    rw [hεm, hlog, ← helldef, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [hvm] at hcm
  have hchim : chiReal L (βm : ℝ) ≤ (|c| + 1) * (ell * s / cG) :=
    (le_abs_self _).trans (hcm.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (by linarith)) (by positivity)))
  -- Gronwall
  set f : ℝ → ℝ := fun b => ∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
    ∂percolationMeasure L b.toNNReal with hfdef
  have hf : ∀ x ∈ Set.Icc a (βc : ℝ),
      DifferentiableAt ℝ f x ∧ |deriv f x| ≤ x⁻¹ * s * f x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hpos : 0 < x.toNNReal := Real.toNNReal_pos.2 hx0
    have hle : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ criticalIntensity L := by
      rw [hβcL]
      exact_mod_cast (Real.toNNReal_le_iff_le_coe.2 hx.2)
    have key := h_truncated_cluster_size_intensity_derivative_bound L hL1 m x.toNNReal hpos hle
    dsimp only at key
    rw [Real.coe_toNNReal x hx0.le] at key
    exact key
  have hG := CriticalTruncatedClusterMeanAndTailUpperBounds.gronwall_aux (f := f) (a := a) (b := (βc : ℝ)) (s := s) ha_pos ha_lt.le hf
  have hfβc : f (βc : ℝ) = ∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
      ∂percolationMeasure L βc := by
    simp only [hfdef, Real.toNNReal_coe]
  have hfa : f a ≤ chiReal L (βm : ℝ) := by
    have := CriticalTruncatedClusterMeanAndTailUpperBounds.trunc_mean_le_chi L m βm (by rw [hβcL]; exact_mod_cast hβm_lt)
    rw [chiReal_coe] at this ⊢
    exact this
  have hexp : s * (Real.log βc - Real.log a) ≤ 2 / (βc : ℝ) := by
    have h1 : Real.log βc - Real.log a = Real.log ((βc : ℝ) / a) :=
      (Real.log_div hβcR.ne' ha_pos.ne').symm
    have h2 : Real.log ((βc : ℝ) / a) ≤ (βc : ℝ) / a - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h3 : (βc : ℝ) / a - 1 = (1 / s) / a := by
      rw [div_sub_one ha_pos.ne']; congr 1; rw [hadef]; ring
    have h4 : s * ((1 / s) / a) = 1 / a := by field_simp
    have h5 : 1 / a ≤ 2 / (βc : ℝ) := by
      rw [div_le_div_iff₀ ha_pos hβcR]; linarith
    calc s * (Real.log βc - Real.log a) ≤ s * ((1 / s) / a) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (h2.trans_eq h3) hs.le
      _ ≤ 2 / (βc : ℝ) := h4.trans_le h5
  have hmean : ∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
      ∂percolationMeasure L βc ≤ (|c| + 1) * E / cG * s * ell := by
    rw [← hfβc]
    calc f (βc : ℝ) ≤ f a * Real.exp (s * (Real.log βc - Real.log a)) := hG
      _ ≤ chiReal L (βm : ℝ) * E :=
          mul_le_mul hfa (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
            (by rw [chiReal_coe]; exact ENNReal.toReal_nonneg)
      _ ≤ (|c| + 1) * (ell * s / cG) * E :=
          mul_le_mul_of_nonneg_right hchim hEpos.le
      _ = (|c| + 1) * E / cG * s * ell := by field_simp
  refine ⟨hmean, ?_⟩
  have h := CriticalTruncatedClusterMeanAndTailUpperBounds.tail_le_of_mean L βc m (by omega) _ hmean
  have hq : (|c| + 1) * E / cG * s * ell / m = (|c| + 1) * E / cG * ell / s := by
    rw [← hs2]; field_simp
  rwa [hq] at h

end Z6
