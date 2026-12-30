module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux3
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Spatial.PivotalPathSwitchingAux

/-! # The smoothed good pivotal part (conditional on its three inputs) -/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary426

lemma sqrt_cs {ι : Type*} (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hwa : Summable fun i => w i * a i) (hwb : Summable fun i => w i * b i) :
    ∑' i, w i * Real.sqrt (a i * b i) ≤
      Real.sqrt ((∑' i, w i * a i) * (∑' i, w i * b i)) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hf : ∀ i, 0 ≤ Real.sqrt (w i * a i) := fun i => Real.sqrt_nonneg _
  have hg : ∀ i, 0 ≤ Real.sqrt (w i * b i) := fun i => Real.sqrt_nonneg _
  have e1 : ∀ i, Real.sqrt (w i * a i) ^ (2 : ℝ) = w i * a i := fun i => by
    rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg (hw i) (ha i))]
  have e2 : ∀ i, Real.sqrt (w i * b i) ^ (2 : ℝ) = w i * b i := fun i => by
    rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg (hw i) (hb i))]
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf hg (by simpa only [e1] using hwa)
    (by simpa only [e2] using hwb)
  simp only [e1, e2] at h
  have e3 : ∀ i, Real.sqrt (w i * a i) * Real.sqrt (w i * b i) = w i * Real.sqrt (a i * b i) :=
    fun i => by
      rw [← Real.sqrt_mul (mul_nonneg (hw i) (ha i)),
        show w i * a i * (w i * b i) = w i ^ 2 * (a i * b i) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw i)]
  simp only [e3] at h
  refine h.trans (le_of_eq ?_)
  rw [show (1 / (2 : ℝ)) = 1 / 2 from rfl, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (tsum_nonneg fun i => mul_nonneg (hw i) (ha i))]

lemma good_real {B β χ ζ τ q h cH M : ℝ} (hχ : 0 < χ) (hζ : 0 < ζ) (hβ : 1 / 2 ≤ β)
    (hB : B ≤ M) (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hh : h = q * (χ * ζ))
    (hcH : 0 ≤ cH) :
    B / (β * χ) * (cH / Real.sqrt ζ * Real.sqrt (τ * h)) ≤
      2 * M * cH * Real.sqrt (τ / χ * q) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.2 hζ
  have e : Real.sqrt (τ * h) = Real.sqrt (τ / χ * q) * (χ * Real.sqrt ζ) := by
    rw [show τ * h = (τ / χ * q) * (χ * Real.sqrt ζ) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hζ.le, hh]; field_simp]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  have e2 : B / (β * χ) * (cH / Real.sqrt ζ * (Real.sqrt (τ / χ * q) * (χ * Real.sqrt ζ))) =
      B / β * (cH * Real.sqrt (τ / χ * q)) := by
    field_simp
  rw [e2]
  have h1 : B / β ≤ 2 * M := by
    calc B / β ≤ M / β := div_le_div_of_nonneg_right hB hβ0.le
      _ ≤ M / (1 / 2) := div_le_div_of_nonneg_left hM (by norm_num) hβ
      _ = 2 * M := by ring
  have h2 : 0 ≤ cH * Real.sqrt (τ / χ * q) := by positivity
  calc B / β * (cH * Real.sqrt (τ / χ * q)) ≤ 2 * M * (cH * Real.sqrt (τ / χ * q)) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by ring

theorem sigmaFinite_scaled (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    SigmaFinite (c • (Measure.count : Measure (Fin 6 → ℤ))) :=
  Measure.sigmaFinite_of_countable (S := Set.range fun x : Fin 6 → ℤ => ({x} : Set (Fin 6 → ℤ)))
    (Set.countable_range _)
    (by
      rintro _ ⟨x, rfl⟩
      rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
      exact lt_top_iff_ne_top.2 hc)
    (by
      ext x
      simp)

lemma pv_measurable (c : ℝ) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => c * (pivotalDist (closeAt U ω) u v : ℝ) /
      Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal := by
  have h1 : Measurable fun ω : Bond → Bool => (pivotalDist (closeAt U ω) u v : ℝ) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
      ((Auxiliary107.pivotalDist_measurable u v).comp (measurable_closeAt U))
  have h2 : Measurable fun ω : Bond → Bool => ((clusterOff U ω u).encard : ℝ≥0∞).toReal :=
    (Bridge.measurable_coe_encard.comp (measurable_clusterOff' U u)).ennreal_toReal
  exact (h1.const_mul c).div h2.sqrt

lemma twoPointOff_empty (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    twoPointOff L β ∅ 0 x = twoPoint L β x := by
  have hcl : ∀ ω : Bond → Bool, closeAt ∅ ω = ω := by
    intro ω; funext e; simp [closeAt]
  unfold twoPointOff twoPoint
  congr 1
  ext ω
  simp [clusterOff, hcl]

lemma normalizedTwoPoint_le_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (y : Fin 6 → ℤ) : normalizedTwoPoint L β y ≤ 1 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ1 : 1 ≤ chiReal L β := one_le_chiReal hβ'
  have hχpos : 0 < chiReal L β := zero_lt_one.trans_le hχ1
  unfold normalizedTwoPoint
  rw [div_le_one hχpos]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β y)).trans
    (by simpa using hχ1)

lemma lambda_le_one {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβh : (1 / 2 : ℝ) ≤ β) {c₀ : ℝ} (hc₀ : 0 < c₀) (hJc : entryJ L ≤ c₀)
    (hentry : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ entryS0 L → flowLambda L b ≤ c₀⁻¹ * entryJ L)
    (hs : entryS0 L / 2 ≤ flowTime L β)
    (hmono : entryS0 L ≤ flowTime L β → ∀ b : ℝ≥0, b ≤ β → entryS0 L ≤ flowTime L b →
      flowLambda L β ≤ flowLambda L b) : flowLambda L β ≤ 1 := by
  have hJ : c₀⁻¹ * entryJ L ≤ 1 := by
    rw [inv_mul_le_iff₀ hc₀]; simpa using hJc
  by_cases h : flowTime L β ≤ entryS0 L
  · exact (hentry β hβ hs h).trans hJ
  · rw [not_le] at h
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    have hs1 : 1 ≤ entryS0 L := by
      rw [entryS0_eq]
      have : 0 ≤ Real.log (rangeCount L) :=
        Real.log_nonneg (by exact_mod_cast rangeCount_pos hL)
      nlinarith
    have hcont : ContinuousOn (flowTime L) (Set.Icc (1 / 2 : ℝ) β) := by
      intro x hx
      have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
      have hxc : ENNReal.ofReal x < criticalIntensity L :=
        (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ'
      exact ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hxpos, hxc⟩).continuousAt.log
        (chiReal_pos hxc).ne').continuousWithinAt
    obtain ⟨b, hb, he⟩ := intermediate_value_Icc hβh hcont
      (show entryS0 L ∈ Set.Icc (flowTime L (1 / 2)) (flowTime L β) from
        ⟨((Auxiliary269.flowTime_half_lt hL).trans_le hs1).le, h.le⟩)
    have hb0 : (0 : ℝ) ≤ b := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hb.1
    let b' : ℝ≥0 := ⟨b, hb0⟩
    have hb'le : b' ≤ β := NNReal.coe_le_coe.1 hb.2
    have hb'c : (b' : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.2 hb'le).trans_lt hβ
    have he' : flowTime L (b' : ℝ) = entryS0 L := he
    have hs0 : 0 ≤ entryS0 L := by linarith
    have h1 := hentry b' hb'c (by rw [he']; linarith) he'.le
    have h2 := hmono h.le b' hb'le he'.ge
    exact h2.trans (h1.trans hJ)

end Auxiliary426

set_option linter.unusedVariables false in
theorem smoothed_pivotal_good_part_bound_of_inputs
    (h_sigmaOff_eq_pivotal_weight : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      let e := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
          zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
      e < ⊤ ∧ sigmaOff L β U u v = flowB L β / ((β : ℝ) * chiReal L β) * e.toReal)
    (h_global_pivotal_exponential_and_cut :
      ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C₂ > (0 : ℝ), ∀ P > (0 : ℝ), ∃ cut > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : (Fin 6 → ℤ)),
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      (susceptibility L β)⁻¹ *
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
            ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
      C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / flowLambda L β ∧
      (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * Real.log (1 / flowLambda L β) < pv U u v ω},
            ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
              zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C₃ * flowLambda L β ^ P))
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
    (cut : ℝ) (hcut : 0 < cut) :
    ∃ C > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let good := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) =>
      ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ pv U u v ω ≤ (cut * Real.log (1 / flowLambda L β))},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
    let G := fun x : (Fin 6 → ℤ) => (good ∅ 0 x).toReal
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    let Q := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L β (x - y))
    (∀ (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
      good U u v ≤ ENNReal.ofReal (C * M * (Real.log (1 / flowLambda L β)) *
        Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β * markedKernel L β (v - u)))) ∧
    (∀ x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * G (x - y)) ≤
      C * M * (Real.log (1 / flowLambda L β)) * Real.sqrt (F x * Q x)) ∧
    ∀ A : ℝ≥0∞, weakN (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • Measure.count)
          (3 / 2) (fun x : (Fin 6 → ℤ) => corrLength L β ^ 6 * F x) ≤ A →
      weakN (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • Measure.count)
          (12 / 7) (fun x : (Fin 6 → ℤ) => corrLength L β ^ 6 * Real.sqrt (F x * Q x)) ≤
        ENNReal.ofReal C * A ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((markedSquareIntegral L β) ^ (1 / 4 : ℝ)) := by
  refine ⟨max (2 * cut) 2, lt_max_of_lt_right (by norm_num), ?_⟩
  intro δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₁, hL₁⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  refine ⟨max (max L₁ 1) ⌈c₀⁻¹⌉₊, ?_⟩
  intro L hL T hEH β hβ hs0 hsT
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : c₀⁻¹ ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  obtain ⟨-, hP2, hP3⟩ := hL₁ L hLL₁ T hEH
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨hhalf, -, -, hGlow, -⟩ := hP3 β hβ hs0 hsT
  obtain ⟨hPB, hEnt⟩ := hEH
  obtain ⟨hδ0, hδ1, hM2, hPB⟩ := hPB
  have hBM : flowB L β ≤ M := (hPB (β : ℝ) β.2 hβ' hs0 hsT).2.2.2.2
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hβpos : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num) hhalf
  have hlam0 : 0 < flowLambda L β := flowLambda_pos hL1 hβpos hβ'
  have hG0 : 0 < flowG L β :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hlam0 _)) hGlow
  have hB0 : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG0.le
  have hJc : entryJ L ≤ c₀ := by
    have h1 : (entryJ L) = ((rangeCount L : ℕ) : ℝ)⁻¹ := (entry_parameters.1 L).1
    rw [h1]
    have h2 : (L : ℝ) ≤ (rangeCount L : ℝ) := by
      exact_mod_cast (by have := two_mul_le_rangeCount L; omega : L ≤ rangeCount L)
    have h3 : (0 : ℝ) < L := by exact_mod_cast hL1
    exact (inv_anti₀ h3 h2).trans (inv_le_of_inv_le₀ hc₀ hLc)
  have hlam1 : flowLambda L β ≤ 1 :=
    Auxiliary426.lambda_le_one hL1 hβ hhalf hc₀ hJc
      (fun b hb h1 h2 => (hEnt b hb h1 h2).2.2.1) hs0
      (fun hle b hb hsb => ((hP2 β hβ hle hsT).2.2.1 b hb hsb).2.2.2)
  have hH : 0 ≤ Real.log (1 / flowLambda L β) :=
    Real.log_nonneg (one_le_one_div hlam0 hlam1)
  have hcH : 0 ≤ cut * Real.log (1 / flowLambda L β) := mul_nonneg hcut.le hH
  have hM0 : 0 ≤ M := by linarith
  have hC2 : 2 * cut ≤ max (2 * cut) 2 := le_max_left _ _
  have hC22 : (2 : ℝ) ≤ max (2 * cut) 2 := le_max_right _ _
  have hq0 : ∀ x, 0 ≤ markedKernel L β x := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hm2 : (volumeMoment L β 2).toReal = chiReal L β * zetaReal L β := by
    rw [volumeMoment_two]; exact volumeSecondMoment_toReal_eq hβ
  intro a pv good G F Q
  -- part one
  have part1 : ∀ (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
      good U u v ≤ ENNReal.ofReal (max (2 * cut) 2 * M * (Real.log (1 / flowLambda L β)) *
        Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β * markedKernel L β (v - u))) := by
    intro U u v
    have hI := Auxiliary426.good_integral_le hβ U u v hζ hcH (pv U u v)
      (Auxiliary426.pv_measurable _ U u v)
    have hhq : (volumeMarkedTwoPoint L β (v - u)).toReal =
        markedKernel L β (v - u) * (chiReal L β * zetaReal L β) := by
      unfold markedKernel
      rw [hm2]
      field_simp
    have hreal := Auxiliary426.good_real (hχ := hχ) (hζ := hζ) hhalf hBM hM0
      (ENNReal.toReal_nonneg (a := twoPointOff L β U u v)) (hq0 (v - u)) hhq hcH
    calc good U u v
        = ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ pv U u v ω ≤ (cut * Real.log (1 / flowLambda L β))},
            ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
              zetaReal L β) * pv U u v ω) ∂percolationMeasure L β := rfl
      _ ≤ ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
          ENNReal.ofReal (cut * Real.log (1 / flowLambda L β) / Real.sqrt (zetaReal L β) *
            Real.sqrt ((twoPointOff L β U u v).toReal *
              (volumeMarkedTwoPoint L β (v - u)).toReal)) := mul_le_mul' le_rfl hI
      _ = ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β) *
          (cut * Real.log (1 / flowLambda L β) / Real.sqrt (zetaReal L β) *
            Real.sqrt ((twoPointOff L β U u v).toReal *
              (volumeMarkedTwoPoint L β (v - u)).toReal))) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hB0 (mul_pos hβpos hχ).le)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (hreal.trans ?_)
          have h0 : 0 ≤ M * Real.log (1 / flowLambda L β) *
              Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β * markedKernel L β (v - u)) :=
            by positivity
          calc 2 * M * (cut * Real.log (1 / flowLambda L β)) *
                Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β *
                  markedKernel L β (v - u))
              = (2 * cut) * (M * Real.log (1 / flowLambda L β) *
                Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β *
                  markedKernel L β (v - u))) := by ring
            _ ≤ max (2 * cut) 2 * (M * Real.log (1 / flowLambda L β) *
                Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β *
                  markedKernel L β (v - u))) := mul_le_mul_of_nonneg_right hC2 h0
            _ = _ := by ring
  refine ⟨part1, ?_, ?_⟩
  · -- part two
    intro x
    have hK0 : 0 ≤ max (2 * cut) 2 * M * Real.log (1 / flowLambda L β) := by positivity
    have hμ0 : ∀ y, 0 ≤ normalizedTwoPoint L β y := fun y =>
      div_nonneg ENNReal.toReal_nonneg hχ.le
    have hμ1 := Auxiliary426.normalizedTwoPoint_le_one hβ
    have hq1 := Auxiliary426.marked_le_one hβ
    have hJ0 := Bridge.interaction_nonneg L
    have hJs := Bridge.summable_interaction L
    have hGle : ∀ y, G y ≤ max (2 * cut) 2 * M * Real.log (1 / flowLambda L β) *
        Real.sqrt (normalizedTwoPoint L β y * markedKernel L β y) := by
      intro y
      have h1 := part1 ∅ 0 y
      rw [Auxiliary426.twoPointOff_empty, sub_zero] at h1
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK0 (Real.sqrt_nonneg _)) h1
    have hsq : ∀ y, Real.sqrt (normalizedTwoPoint L β y * markedKernel L β y) ≤ 1 := fun y =>
      Real.sqrt_le_one.2 ((mul_le_of_le_one_left (hq0 y) (hμ1 y)).trans (hq1 y))
    have hsa : Summable fun y => interaction L y * normalizedTwoPoint L β (x - y) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hJ0 y) (hμ0 _))
        (fun y => mul_le_of_le_one_right (hJ0 y) (hμ1 _)) hJs
    have hsb : Summable fun y => interaction L y * markedKernel L β (x - y) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hJ0 y) (hq0 _))
        (fun y => mul_le_of_le_one_right (hJ0 y) (hq1 _)) hJs
    have hsR : Summable fun y => interaction L y *
        Real.sqrt (normalizedTwoPoint L β (x - y) * markedKernel L β (x - y)) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hJ0 y) (Real.sqrt_nonneg _))
        (fun y => mul_le_of_le_one_right (hJ0 y) (hsq _)) hJs
    have hterm : ∀ y, interaction L y * G (x - y) ≤ max (2 * cut) 2 * M *
        Real.log (1 / flowLambda L β) * (interaction L y *
          Real.sqrt (normalizedTwoPoint L β (x - y) * markedKernel L β (x - y))) := fun y => by
      calc interaction L y * G (x - y) ≤ interaction L y * (max (2 * cut) 2 * M *
          Real.log (1 / flowLambda L β) *
          Real.sqrt (normalizedTwoPoint L β (x - y) * markedKernel L β (x - y))) :=
            mul_le_mul_of_nonneg_left (hGle _) (hJ0 y)
        _ = _ := by ring
    have hsG : Summable fun y => interaction L y * G (x - y) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hJ0 y) ENNReal.toReal_nonneg)
        (fun y => (hterm y).trans (by
          calc _ ≤ max (2 * cut) 2 * M * Real.log (1 / flowLambda L β) * interaction L y :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hJ0 y) (hsq _)) hK0
            _ = interaction L y * (max (2 * cut) 2 * M * Real.log (1 / flowLambda L β)) := by
                ring))
        (hJs.mul_right _)
    calc ∑' y, interaction L y * G (x - y)
        ≤ ∑' y, max (2 * cut) 2 * M * Real.log (1 / flowLambda L β) * (interaction L y *
          Real.sqrt (normalizedTwoPoint L β (x - y) * markedKernel L β (x - y))) :=
          Summable.tsum_le_tsum hterm hsG (hsR.mul_left _)
      _ = max (2 * cut) 2 * M * Real.log (1 / flowLambda L β) * ∑' y, interaction L y *
          Real.sqrt (normalizedTwoPoint L β (x - y) * markedKernel L β (x - y)) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Auxiliary426.sqrt_cs (interaction L) (fun y => normalizedTwoPoint L β (x - y))
            (fun y => markedKernel L β (x - y)) hJ0 (fun y => hμ0 _) (fun y => hq0 _) hsa hsb) hK0
  · -- part three
    intro A hA
    have hξ0 : 0 ≤ corrLength L β := corrLength_nonneg L β
    have hμ0 : ∀ y, 0 ≤ normalizedTwoPoint L β y := fun y =>
      div_nonneg ENNReal.toReal_nonneg hχ.le
    have hJ0 := Bridge.interaction_nonneg L
    have hF0 : ∀ x, 0 ≤ F x := fun x => tsum_nonneg fun y => mul_nonneg (hJ0 y) (hμ0 _)
    have hQ0 : ∀ x, 0 ≤ Q x := fun x => tsum_nonneg fun y => mul_nonneg (hJ0 y) (hq0 _)
    have hfun : (fun x : Fin 6 → ℤ => corrLength L β ^ 6 * Real.sqrt (F x * Q x)) =
        fun x => Real.sqrt ((corrLength L β ^ 6 * F x) * (corrLength L β ^ 6 * Q x)) := by
      funext x
      rw [show (corrLength L β ^ 6 * F x) * (corrLength L β ^ 6 * Q x) =
        (corrLength L β ^ 6) ^ 2 * (F x * Q x) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (pow_nonneg hξ0 6)]
    rw [hfun]
    have hI0 : 0 ≤ markedSquareIntegral L β := integral_nonneg fun θ => sq_nonneg _
    have hI : ∫⁻ x, ENNReal.ofReal ((corrLength L β ^ 6 * Q x) ^ 2)
        ∂(ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • (Measure.count : Measure (Fin 6 → ℤ))) ≤
        ENNReal.ofReal (markedSquareIntegral L β) := by
      rcases hξ0.eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · rw [lintegral_smul_measure, lintegral_count, smul_eq_mul]
        have e : ∀ x, ENNReal.ofReal ((corrLength L β ^ 6 * Q x) ^ 2) =
            ENNReal.ofReal (corrLength L β ^ 12) * ENNReal.ofReal (Q x ^ 2) := fun x => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        simp_rw [e]
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show (corrLength L β ^ 6)⁻¹ * corrLength L β ^ 12 = corrLength L β ^ 6 by
            field_simp]
        exact (mul_le_mul' le_rfl (Auxiliary426.conv_sq_le hL1 hβ)).trans (Auxiliary426.parseval_marked hβ)
    have := Auxiliary426.sigmaFinite_scaled (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹)) ENNReal.ofReal_ne_top
    have hw := Auxiliary426.weak_holder (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) •
      (Measure.count : Measure (Fin 6 → ℤ))) (fun x => corrLength L β ^ 6 * F x)
      (fun x => corrLength L β ^ 6 * Q x) (fun x => mul_nonneg (pow_nonneg hξ0 6) (hF0 x))
      (fun x => mul_nonneg (pow_nonneg hξ0 6) (hQ0 x)) (measurable_of_countable _)
      (measurable_of_countable _) hA hI
    refine hw.trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hI0 (by norm_num)]
    gcongr

end Z6
