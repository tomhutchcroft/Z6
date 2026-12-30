module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux2
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux4
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux5

/-! # Initial Taylor estimates for the scalar ratios -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary383

set_option linter.unusedVariables false in
theorem scalar_ratio_initial_taylor_estimates_of_inputs
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
              C * corrLength L βt ^ (2 * n) ∧
            volumeBiased L βt (finLift fun A => ENNReal.ofReal
                ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                  ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
            ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
            ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
              |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    ∀ b y : ℝ≥0, b ≤ β → flowTime L β - H / 2 ≤ flowTime L b →
      y ≤ b → flowTime L y = flowTime L b - H / 2 →
      Summable (fun z => (sigmaLaw L y z : ℂ) • mFourier z θ) ∧
      |(phi L y θ)⁻¹ - 1 - ρ y| ≤ C * ρ y ^ 2 ∧
      |a y - 1| ≤ C * (d * ρ y + ρ y ^ 2) ∧
      |phi L y θ - 1 + ρ y| ≤ C * ρ y ^ 2 ∧
      |ω y - 1 + (2 + uRate L y) * ρ y| ≤ C * ρ y ^ 2 ∧
      torusFreqNorm θ * corrLength L y ≤ C * R * d ^ (1 / 4 : ℝ) := by
  obtain ⟨Cm, Lm, hm⟩ := h_uniform_spatial_moments 2 (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hw⟩ :=
    h_stopped_scale_window 1 1 zero_le_one one_pos δ M c₀ K K' hc₀ hc₀₁
  set c4 : ℝ := max (max Cm (K 2)) (max Cσ 1) with hc4
  have hc41 : 1 ≤ c4 := le_trans (le_max_right _ _) (le_max_right _ _)
  set cT : ℝ := 432 * c4 with hcT
  have hcTpos : 0 < cT := by positivity
  set ρ₀ : ℝ := min (1 / 4) (1 / (4 * cT)) with hρ₀def
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  set d₀ : ℝ := min 1 (min ((ρ₀ / 3) ^ 4) ((1 / (2 * Cw)) ^ 2)) with hd₀def
  have hd₀ : 0 < d₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_log_rangeCount.eventually_ge_atTop (Ct / d₀))
  refine ⟨max (12 * cT + 8) 2, lt_max_of_lt_right two_pos,
    max (max 1 (max Lm Lw)) n, ?_⟩
  intro L hL T hH hσ β hβ hs0 hT θ d R hR H ω a ρ b y hb hbH hyb hyt
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL1, hLm, hLw⟩, hLn⟩ := hL
  have hlogN : 0 ≤ Real.log (rangeCount L) :=
    Real.log_nonneg (by exact_mod_cast rangeCount_pos hL1)
  have hs0big : Ct / d₀ ≤ entryS0 L := by
    have := hn L hLn
    rw [entryS0_eq]; nlinarith
  have hs0pos : 0 < entryS0 L := lt_of_lt_of_le (by positivity) hs0big
  obtain ⟨hwA, hwB, hwC⟩ := hw L hLw T hH
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hCβ := hwC β hβ (by linarith) hT
  have hβpos : 0 < β := by
    have := hCβ.1
    exact_mod_cast (lt_of_lt_of_le (by norm_num) this : (0 : ℝ) < β)
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβpos
  obtain ⟨-, -, -, hcmp, havail⟩ := hwB β hβ hs0 hT
  have hd : 0 < d := flowLambda_pos' hL1 hβpos hβ
  have hdle : d ≤ d₀ := by
    have h1 : flowTime L β ≤ Ct / d := hCβ.2.2.1
    rw [le_div_iff₀ hd] at h1
    have h2 : entryS0 L * d ≤ Ct := le_trans (mul_le_mul_of_nonneg_right hs0 hd.le) h1
    have h3 : Ct ≤ entryS0 L * d₀ := by
      rw [div_le_iff₀ hd₀] at hs0big; exact hs0big
    exact le_of_mul_le_mul_left (h2.trans h3) hs0pos
  have hd1 : d ≤ 1 := hdle.trans (min_le_left _ _)
  have hdρ : d ≤ (ρ₀ / 3) ^ 4 := hdle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdw : d ≤ (1 / (2 * Cw)) ^ 2 := hdle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hH0 : 0 ≤ H := Real.log_nonneg (one_le_one_div hd hd1)
  obtain ⟨βs, -, hβs1, hβs2⟩ := havail
  have hbβ : flowTime L b ≤ flowTime L β :=
    Auxiliary269.flowTime_mono_real b.coe_nonneg (NNReal.coe_le_coe.2 hb) hβ'
  have hyβ : y ≤ β := hyb.trans hb
  have hycrit : (y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 hyβ).trans_lt hβ
  have hlo : entryS0 L / 2 ≤ flowTime L y := by
    have : flowTime L βs = flowTime L β - 1 * Real.log (1 / flowLambda L β) := hβs2
    have e : H = Real.log (1 / flowLambda L β) := rfl
    linarith
  have hhi : flowTime L y ≤ T := by linarith
  have hCy := hwC y hycrit hlo hhi
  have hy0 : 0 < y := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hCy.1 : (0 : ℝ) < y)
  have hξ0 : 0 ≤ corrLength L y := Real.sqrt_nonneg _
  have hM4 : twoPointMoment L y 4 ≤ c4 * corrLength L y ^ 4 ∧
      sigmaMoment L y 4 ≤ c4 * corrLength L y ^ 4 := by
    have hp4 : 0 ≤ corrLength L y ^ 4 := by positivity
    by_cases hs : entryS0 L ≤ flowTime L y
    · have h1 : twoPointMoment L y 4 + sigmaMoment L y 4 ≤ Cm * corrLength L y ^ 4 :=
        (hm L hLm T hH y hycrit hs hhi).1
      have n1 := twoPointMoment_nonneg' L y 4
      have n2 := sigmaMoment_nonneg' hycrit 4
      have : Cm * corrLength L y ^ 4 ≤ c4 * corrLength L y ^ 4 :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hp4
      constructor <;> linarith
    · have hle := (not_le.1 hs).le
      obtain ⟨-, hh⟩ := hH
      obtain ⟨-, -, -, -, -, -, hmom, -⟩ := hh y hycrit hlo hle
      have h1 : twoPointMoment L y 4 ≤ K 2 * corrLength L y ^ 4 := hmom 2
      have h2 : sigmaMoment L y 4 ≤ Cσ * corrLength L y ^ 4 := (hσ y hycrit hlo hle).2
      constructor
      · exact h1.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_left _ _)) hp4)
      · exact h2.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) hp4)
  have f0 := h_spatial_moment_flow L hL1 y hy0 hycrit 0
  have f2 := h_spatial_moment_flow L hL1 y hy0 hycrit 2
  have f4 := h_spatial_moment_flow L hL1 y hy0 hycrit 4
  have hsum := sigmaMoment_zero hy0 hycrit f0.2.2.2.1
  have tp := phi_taylor hycrit θ f2.1 f4.1
  have tw := omega_taylor hycrit θ f0.2.1 hsum f2.2.1 f4.2.1
  have hM2 : twoPointMoment L y 2 = xiSqReal L y := f2.2.2.2.2.1
  have hσ2 : sigmaMoment L y 2 = (2 + uRate L y) * xiSqReal L y := f2.2.2.2.2.2.1
  have hxi : corrLength L y ^ 2 = xiSqReal L y :=
    Real.sq_sqrt (hM2 ▸ twoPointMoment_nonneg' L y 2)
  set q : ℝ := torusFreqNorm θ * corrLength L y with hq
  have hq0 : 0 ≤ q := mul_nonneg (by unfold torusFreqNorm; positivity) hξ0
  have hq2 : q ^ 2 = torusFreqNorm θ ^ 2 * xiSqReal L y := by rw [hq, mul_pow, hxi]
  have hq4 : q ^ 4 = torusFreqNorm θ ^ 4 * corrLength L y ^ 4 := by rw [hq, mul_pow]
  have hbound : ∀ M4 : ℝ, M4 ≤ c4 * corrLength L y ^ 4 →
      3 * torusFreqNorm θ ^ 4 * M4 ≤ cT * (q ^ 2 / 12) ^ 2 := by
    intro M4 h
    have : (q ^ 2 / 12) ^ 2 = q ^ 4 / 144 := by ring
    rw [this, hq4, hcT]
    have : 0 ≤ torusFreqNorm θ ^ 4 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h this
    calc 3 * torusFreqNorm θ ^ 4 * M4 = 3 * (torusFreqNorm θ ^ 4 * M4) := by ring
      _ ≤ 3 * (torusFreqNorm θ ^ 4 * (c4 * corrLength L y ^ 4)) := by linarith
      _ = 432 * c4 * (torusFreqNorm θ ^ 4 * corrLength L y ^ 4 / 144) := by ring
  have hp : |phi L y θ - 1 + q ^ 2 / 12| ≤ cT * (q ^ 2 / 12) ^ 2 := by
    have : torusFreqNorm θ ^ 2 * twoPointMoment L y 2 / 12 = q ^ 2 / 12 := by
      rw [hM2, hq2]
    rw [this] at tp
    exact tp.trans (hbound _ hM4.1)
  have hw' : |(∑' z, (sigmaLaw L y z : ℂ) • mFourier z θ).re - 1 +
      (2 + uRate L y) * (q ^ 2 / 12)| ≤ cT * (q ^ 2 / 12) ^ 2 := by
    have : torusFreqNorm θ ^ 2 * sigmaMoment L y 2 / 12 = (2 + uRate L y) * (q ^ 2 / 12) := by
      rw [hσ2, hq2]; ring
    rw [this] at tw
    exact tw.trans (hbound _ hM4.2)
  -- scale comparison
  have hh : flowTime L β - flowTime L y ≤ 1 * Real.log (1 / flowLambda L β) := by
    have e : H = Real.log (1 / flowLambda L β) := rfl
    linarith
  obtain ⟨hlam2, -, hxi', -⟩ := hcmp y hyβ hh
  have hlu : |uRate L y| ≤ flowLambda L y := uRate_abs_le hL1 hδ hH hy0 hycrit hlo hhi
  have hu2 : |uRate L y| ≤ 2 * d := hlu.trans hlam2
  have hxiβ : 0 < xiSqReal L β := by
    have h := flowS_pos hL1 hβr hβ'
    unfold flowS at h
    exact (div_pos_iff_of_pos_right (chiReal_pos hβ')).1 h
  have hH2 : H / 2 ≤ flowTime L β - flowTime L y := by linarith
  have hRq : torusFreqNorm θ * corrLength L β ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  have htf : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  have hqR : q ^ 2 ≤ 2 * R ^ 2 * Real.sqrt d :=
    scale_core hCw hd hdw rfl hH2 hxiβ hxi' hxi (Real.sq_sqrt hxiβ.le) htf
      (Real.sqrt_nonneg _) hRq
  obtain ⟨k1, k2, k3, k4, k5⟩ := final_core hcTpos hd hd1 hdρ hR0 hR hqR hp hw' hu2
  refine ⟨summable_sigma_transform hycrit θ f0.2.1, k1, ?_, k3, k4, k5⟩
  show |(∑' z, (sigmaLaw L (y : ℝ) z : ℂ) • mFourier z θ).re /
    phi L (y : ℝ).toNNReal θ ^ 2 - 1| ≤ _
  rw [Real.toNNReal_coe]
  exact k2

end Z6

end
