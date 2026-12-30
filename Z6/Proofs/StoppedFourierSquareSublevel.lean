module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Stopped Fourier square sublevel estimate

We split the fourth power using the Fourier transform at a suitable earlier susceptibility.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem phi_nonneg {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : UnitAddTorus (Fin 6)) : 0 ≤ phi L b k := by
  rw [← fourier_mark_norm hb k, volumeBiasedReal]
  exact div_nonneg (integral_nonneg fun _ => by positivity) (chiReal_pos (by simpa using hb)).le

private theorem earlier_susceptibility {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβhalf : (1 / 2 : ℝ) ≤ β)
    (hentry : 1 ≤ entryS0 L / 2) {y : ℝ} (hy₀ : Real.exp (entryS0 L / 2) ≤ y)
    (hyβ : y ≤ chiReal L β) :
    ∃ b : ℝ≥0, b ≤ β ∧ chiReal L b = y ∧ entryS0 L / 2 ≤ flowTime L b := by
  have hy : 0 < y := (Real.exp_pos _).trans_le hy₀
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hcont : ContinuousOn (flowTime L) (Set.Icc (1 / 2 : ℝ) β) := by
    intro x hx
    have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ'
    exact ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hxpos, hxc⟩).continuousAt.log
      (chiReal_pos hxc).ne').continuousWithinAt
  have hstart : entryS0 L / 2 ≤ Real.log y :=
    (Real.le_log_iff_exp_le hy).2 hy₀
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc hβhalf hcont
    (show Real.log y ∈ Set.Icc (flowTime L (1 / 2)) (flowTime L β) from
      ⟨(Auxiliary269.flowTime_half_lt hL).le.trans (hentry.trans hstart), Real.log_le_log hy hyβ⟩)
  have hb' : ENNReal.ofReal b < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ'
  refine ⟨⟨b, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hb.1⟩, hb.2, ?_, he.symm ▸ hstart⟩
  change chiReal L b = y
  rw [← exp_flowTime hb', he, Real.exp_log hy]

private theorem corr_length_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb₀ : 0 < (b : ℝ))
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < corrLength L b := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  exact Real.sqrt_pos_of_pos ((div_pos_iff_of_pos_right (chiReal_pos hb')).1 (flowS_pos hL hb₀ hb'))

private theorem fourth_power_split {x y u v m : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hum : u ≤ m) :
    u ^ 4 ≤ 16 * (y / x) ^ 4 * v ^ 4 + (4 * m ^ 2 / x ^ 2) * (x * u - y * v) ^ 2 := by
  by_cases h : x * u ≤ 2 * (y * v)
  · have hle : u ≤ 2 * (y / x) * v := by
      calc
        u ≤ 2 * (y * v) / x := (le_div_iff₀ hx).2 (by linarith)
        _ = _ := by ring
    calc
      u ^ 4 ≤ (2 * (y / x) * v) ^ 4 := pow_le_pow_left₀ hu hle 4
      _ = 16 * (y / x) ^ 4 * v ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hle : u ≤ 2 / x * (x * u - y * v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx]
      linarith
    have hum2 : u ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu hum 2
    have hdiff2 := pow_le_pow_left₀ hu hle 2
    calc
      u ^ 4 = u ^ 2 * u ^ 2 := by ring
      _ ≤ m ^ 2 * (2 / x * (x * u - y * v)) ^ 2 :=
        mul_le_mul hum2 hdiff2 (sq_nonneg _) (sq_nonneg _)
      _ = (4 * m ^ 2 / x ^ 2) * (x * u - y * v) ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem integral_sq_le_of_eLpNorm {d : UnitAddTorus (Fin 6) → ℝ} (hd : Continuous d)
    {D : ℝ} (hD : 0 ≤ D) (h : eLpNorm (fun k => (d k : ℂ)) 2 volume ≤ ENNReal.ofReal D) :
    (∫ k, d k ^ 2) ≤ D ^ 2 := by
  have hdc : Continuous (fun k => (d k : ℂ)) := Complex.continuous_ofReal.comp hd
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := (2 : ℝ≥0))
    (by norm_num) hdc.aestronglyMeasurable
  have hsq : eLpNorm (fun k => (d k : ℂ)) 2 volume ^ 2 =
      ∫⁻ k, ENNReal.ofReal (d k ^ 2) := by
    convert hnorm using 1
    · norm_num [ENNReal.rpow_natCast]
    · apply lintegral_congr
      intro k
      norm_num [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg (d k)), sq_abs]
  have hi : Integrable (fun k => d k ^ 2) volume := (hd.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg D)).1
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ← hsq, ENNReal.ofReal_pow hD]
  exact pow_le_pow_left' h 2

private theorem sublevel_integral {L : ℕ} {β b : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hξb : 0 < corrLength L b) {m Q D : ℝ} (hD : 0 ≤ D)
    (hQ : (∫ k, phi L b k ^ 4 ∂nuMeasure L b) ≤ Q)
    (hDiff : eLpNorm (fun k => (chiReal L β : ℂ) * phiHat L β k -
      (chiReal L b : ℂ) * phiHat L b k) 2 volume ≤ ENNReal.ofReal D) :
    (∫⁻ k in {k | phi L β k ≤ m}, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (16 * Q * (chiReal L b / chiReal L β) ^ 4 *
        (corrLength L β ^ 6 / corrLength L b ^ 6) +
        (4 * m ^ 2 / chiReal L β ^ 2) * corrLength L β ^ 6 * D ^ 2) := by
  let x := chiReal L β
  let y := chiReal L b
  let d := fun k => x * phi L β k - y * phi L b k
  let s := {k | phi L β k ≤ m}
  have hx : 0 < x := chiReal_pos (by simpa using hβ)
  have hy : 0 < y := chiReal_pos (by simpa using hb)
  have hβc := Auxiliary215.continuous_phi hβ
  have hbc := Auxiliary215.continuous_phi hb
  have hdc : Continuous d := (hβc.const_mul x).sub (hbc.const_mul y)
  have hDvol : (∫ k, d k ^ 2) ≤ D ^ 2 := by
    apply integral_sq_le_of_eLpNorm hdc hD
    simpa only [d, x, y, Complex.ofReal_sub, Complex.ofReal_mul, phiHat_eq_ofReal_phi] using hDiff
  have hQi : (∫ k, phi L b k ^ 4) ≤ Q / corrLength L b ^ 6 := by
    apply (le_div_iff₀ (pow_pos hξb 6)).2
    rw [mul_comm]
    simpa only [nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
        0 ≤ corrLength L b ^ 6), smul_eq_mul] using hQ
  have hi {p : ℕ} {f : UnitAddTorus (Fin 6) → ℝ} (hf : Continuous f)
      (μ : Measure (UnitAddTorus (Fin 6))) [IsFiniteMeasure μ] : Integrable (fun k => f k ^ p) μ :=
    (hf.pow p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ k, k ∈ s → phi L β k ^ 4 ≤
      16 * (y / x) ^ 4 * phi L b k ^ 4 + (4 * m ^ 2 / x ^ 2) * d k ^ 2 :=
    fun k hk => fourth_power_split hx hy (phi_nonneg hβ k) hk
  have hsplit : (∫ k in s, phi L β k ^ 4) ≤
      16 * (y / x) ^ 4 * (∫ k, phi L b k ^ 4) + (4 * m ^ 2 / x ^ 2) * ∫ k, d k ^ 2 := by
    calc
      _ ≤ ∫ k in s, (16 * (y / x) ^ 4 * phi L b k ^ 4 + (4 * m ^ 2 / x ^ 2) * d k ^ 2) := by
        exact setIntegral_mono_on (hi hβc _)
          (((hi hbc _).const_mul _).add ((hi hdc _).const_mul _))
          (measurableSet_le hβc.measurable measurable_const) hp
      _ ≤ ∫ k, (16 * (y / x) ^ 4 * phi L b k ^ 4 + (4 * m ^ 2 / x ^ 2) * d k ^ 2) :=
        setIntegral_le_integral (((hi hbc _).const_mul _).add ((hi hdc _).const_mul _))
          (Eventually.of_forall fun _ => by positivity)
      _ = _ := by
        rw [integral_add ((hi hbc _).const_mul _) ((hi hdc _).const_mul _)]
        simp only [integral_const_mul]
  change (∫⁻ k in s, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ _
  rw [nuMeasure, setLIntegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (hi hβc _) (Eventually.of_forall fun _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ corrLength L β ^ 6 *
        (16 * (y / x) ^ 4 * (Q / corrLength L b ^ 6) + (4 * m ^ 2 / x ^ 2) * D ^ 2) :=
      mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add
        (mul_le_mul_of_nonneg_left hQi (by positivity))
        (mul_le_mul_of_nonneg_left hDvol (by positivity)))) (by positivity)
    _ = _ := by dsimp only [x, y]; ring

private theorem square_integral_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb₀ : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {τ : ℝ}
    (hstop : |flowV L b ^ 2 *
        (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) *
            twoPoint L b (-z)).toReal / chiReal L b / flowLambda L b - 1| ≤ τ) :
    Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
      (∫ k, phi L b k ^ 4 ∂nuMeasure L b) ≤ (1 + τ) * continuumC4 := by
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  have hlambda := flowLambda_pos hL (NNReal.coe_pos.2 hb₀) (by simpa using hb)
  rw [square_diagram_normalization hL hb₀ hb] at hstop
  have hratio : flowLambda L b / continuumC4 * (∫ k, phi L b k ^ 4 ∂nuMeasure L b) /
      flowLambda L b = (∫ k, phi L b k ^ 4 ∂nuMeasure L b) / continuumC4 := by
    field_simp
  rw [hratio] at hstop
  refine ⟨((Auxiliary215.continuous_phi hb).pow 4).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), (div_le_iff₀ hC).1 ?_⟩
  linarith [(abs_le.mp hstop).2]

set_option linter.unusedVariables false in
/-- The square stop is imposed throughout the history. The history starts at s₀/2, so x₀ is exp(s₀/2). -/
theorem stopped_fourier_square_sublevel_of_inputs
    (h_stopped_fourier_susceptibility_difference : ∀ (Q : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ flowTime L β → Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
      (∫ k, phi L b k ^ 4 ∂nuMeasure L b) ≤ Q) →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
    let f (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := (chiReal L b : ℂ) * phiHat L b k
    let a (b : ℝ≥0) := chiReal L b ^ 3 / corrLength L b ^ 6
    a βy ≤ a β ∧ eLpNorm (fun k => f β k - f βy k) 2 volume ≤
      ENNReal.ofReal (C * Real.sqrt (a β) / (flowG L β * Real.sqrt (chiReal L βy))))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (τ : ℝ) (hτ : 0 < τ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ flowTime L β → |ratio b - 1| ≤ τ) →
    ∀ m ≥ (0 : ℝ), (∫⁻ k in {k | phi L β k ≤ m}, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (C * (Real.exp (entryS0 L / 2) / chiReal L β + m / flowG L β)) := by
  let Q := (1 + τ) * continuumC4
  have hQ : 0 < Q := by dsimp [Q, continuumC4]; positivity
  obtain ⟨A, hA, Ld, hd⟩ :=
    h_stopped_fourier_susceptibility_difference Q δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, Ct, _, Cw, _, Ca, _, Lw, hw⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Le, he⟩ := eventually_atTop.mp (tendsto_log_rangeCount.eventually_ge_atTop 1)
  let C := 16 * Q + 4 * A ^ 2
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, max (max Ld Lw) (max Le 1), ?_⟩
  intro L hlarge T hist β hβ hβentry hβT square ratio hstop m hm
  have hL : 1 ≤ L := by omega
  have heL : 1 ≤ entryS0 L / 2 := by
    have hlog := he L (by omega)
    rw [entryS0_eq]
    nlinarith
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hscale := (hw L (by omega) T hist).2.2
  -- The square stop supplies the same fourth-moment bound at every earlier intensity.
  have square_bound (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hb₀ : entryS0 L / 2 ≤ flowTime L b) (hbt : flowTime L b ≤ flowTime L β) :
      Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
        (∫ k, phi L b k ^ 4 ∂nuMeasure L b) ≤ Q := by
    have hbpos : 0 < b := NNReal.coe_pos.1 (by linarith [(hscale b hb hb₀ (hbt.trans hβT)).1])
    exact square_integral_bound hL hbpos hb (hstop b hb hb₀ hbt)
  obtain ⟨hβhalf, _, _, hGbound, _⟩ := hscale β hβ hhalf hβT
  have hβpos : 0 < (β : ℝ) := by linarith
  let x := chiReal L β
  let x₀ := Real.exp (entryS0 L / 2)
  let G := flowG L β
  have hx : 0 < x := chiReal_pos hβ'
  have hx₀ : 0 < x₀ := Real.exp_pos _
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos (flowLambda_pos hL hβpos hβ') _)).trans_le hGbound
  by_cases hmG : G ≤ m
  · obtain ⟨hi, hq⟩ := square_bound β hβ hhalf le_rfl
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (∫ k, phi L β k ^ 4 ∂nuMeasure L β) ≤ C * (x₀ / x + m / G)
    have hle : 1 ≤ x₀ / x + m / G :=
      ((one_le_div hG).2 hmG).trans (le_add_of_nonneg_left (div_nonneg hx₀.le hx.le))
    exact hq.trans (le_trans (by dsimp [C]; nlinarith [sq_nonneg A])
      (le_mul_of_one_le_right hCpos.le hle))
  · let y := max x₀ (m / G * x)
    have hy : 0 < y := hx₀.trans_le (le_max_left _ _)
    have hmx : m / G * x ≤ x := mul_le_of_le_one_left hx.le ((div_le_one hG).2 (le_of_not_ge hmG))
    have hx₀x : x₀ ≤ x := by
      change Real.exp (entryS0 L / 2) ≤ chiReal L β
      rw [← exp_flowTime hβ']
      exact Real.exp_le_exp.2 hhalf
    obtain ⟨b, hbβ, hbχ, hbh⟩ :=
      earlier_susceptibility hL hβ hβhalf heL (y := y) (le_max_left _ _) (max_le hx₀x hmx)
    have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.2 hbβ).trans_lt hβ
    have hbt : flowTime L b ≤ flowTime L β := Auxiliary269.time_mono hbβ (susceptibility_lt_top hβ).ne
    have hbpos : 0 < (b : ℝ) := by linarith [(hscale b hb hbh (hbt.trans hβT)).1]
    have hξb := corr_length_pos hL hbpos hb
    let X := corrLength L β ^ 6
    let Y := corrLength L b ^ 6
    have hX : 0 < X := pow_pos (corr_length_pos hL hβpos hβ) 6
    have hY : 0 < Y := pow_pos hξb 6
    let D := A * Real.sqrt (x ^ 3 / X) / (G * Real.sqrt y)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hdiff := hd L (by omega) T hist β hβ hβentry hβT square_bound b hbβ hbh
    have hamono : y ^ 3 / Y ≤ x ^ 3 / X := by simpa only [x, X, Y, hbχ] using hdiff.1
    have hnorm : eLpNorm (fun k => (chiReal L β : ℂ) * phiHat L β k -
        (chiReal L b : ℂ) * phiHat L b k) 2 volume ≤ ENNReal.ofReal D := by
      simpa only [D, x, X, G, hbχ] using hdiff.2
    have hsub := sublevel_integral hβ hb hξb hD (square_bound b hb hbh hbt).2 hnorm (m := m)
    rw [hbχ] at hsub
    refine hsub.trans (ENNReal.ofReal_le_ofReal ?_)
    change 16 * Q * (y / x) ^ 4 * (X / Y) + (4 * m ^ 2 / x ^ 2) * X * D ^ 2 ≤
      C * (x₀ / x + m / G)
    -- The factors from changing the Haar scaling cancel against monotonicity of a.
    have hfirst : 16 * Q * (y / x) ^ 4 * (X / Y) ≤ 16 * Q * (y / x) := by
      calc
        _ = (16 * Q * (y / x)) * ((y ^ 3 / Y) / (x ^ 3 / X)) := by
          field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hamono)
    have hr : m / G ≤ y / x := (le_div_iff₀ hx).2 (le_max_right _ _)
    have hsecond : (4 * m ^ 2 / x ^ 2) * X * D ^ 2 ≤ 4 * A ^ 2 * (y / x) := by
      have hDsq : D ^ 2 = A ^ 2 * (x ^ 3 / X) / (G ^ 2 * y) := by
        dsimp only [D]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hy.le]
      calc
        _ = 4 * A ^ 2 * ((m / G) ^ 2 / (y / x)) := by
          rw [hDsq]
          field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (div_pos hy hx), ← sq]
          exact pow_le_pow_left₀ (div_nonneg hm hG.le) hr 2
    have hyr : y / x ≤ x₀ / x + m / G := by
      rw [div_le_iff₀ hx, add_mul, div_mul_cancel₀ x₀ hx.ne']
      exact max_le (le_add_of_nonneg_right (mul_nonneg (div_nonneg hm hG.le) hx.le))
        (le_add_of_nonneg_left hx₀.le)
    calc
      _ ≤ 16 * Q * (y / x) + 4 * A ^ 2 * (y / x) := add_le_add hfirst hsecond
      _ = C * (y / x) := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hyr hCpos.le

end Z6
