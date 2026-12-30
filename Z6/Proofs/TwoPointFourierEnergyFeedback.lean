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
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux

/-!
# Fourier energy feedback

The conditional theorem `two_point_fourier_energy_feedback_of_inputs` takes the weak-norm feedback
bound (`smoothed_endpoint_weak_feedback`) and the stopped scale window as hypotheses.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary336

private theorem entry_S_cube {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hc₀ : 0 < c₀) (hist : EntryHistory L δ M c₀ K K' T) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbt : flowTime L b = entryS0 L)
    (hbT : entryS0 L ≤ T) (hb12 : 1 / 2 ≤ (b : ℝ))
    (hV : (b : ℝ) ^ 2 * flowG L b ^ 2 ≤ flowV L b) :
    flowS L b ^ 3 ≤ continuumC4 * (16 * M ^ 4) / c₀ * (rangeCount L : ℝ) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hs0 : 0 ≤ entryS0 L := sq_nonneg _
  have hb0 : 0 < (b : ℝ) := by linarith
  obtain ⟨hG, hlo, -, -⟩ := hist.2 b hb (by rw [hbt]; linarith) hbt.le
  obtain ⟨-, -, hM2, hprov⟩ := hist.1
  have hB : flowB L b ≤ M :=
    (hprov (b : ℝ) b.coe_nonneg hb' (by rw [hbt]; linarith) (by rw [hbt]; exact hbT)).2.2.2.2
  have hG2 : flowG L b ≤ 2 := Auxiliary69.flowG_le_two hb hb12 hV
  have hGpos : 0 < flowG L b := by linarith
  have hVpos := flowV_pos hb'
  have hM0 : 0 < M := by linarith
  have hsq : Real.sqrt (flowV L b) ≤ M * flowG L b := by
    have := hB
    unfold flowB at this
    rwa [div_le_iff₀ hGpos] at this
  have hsq2 : Real.sqrt (flowV L b) ≤ 2 * M := by nlinarith
  have hV4 : flowV L b ≤ (2 * M) ^ 2 := by
    calc flowV L b = Real.sqrt (flowV L b) ^ 2 := (Real.sq_sqrt hVpos.le).symm
      _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq2 2
  have hSpos := flowS_pos hL hb0 hb'
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hj : entryJ L = (rangeCount L : ℝ)⁻¹ := rfl
  have hlam : 0 < c₀ * entryJ L := mul_pos hc₀ (entryJ_pos hL)
  have hlampos : 0 < flowLambda L b := hlam.trans_le hlo
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hdef : flowLambda L b * flowS L b ^ 3 = continuumC4 * flowV L b ^ 2 := by
    unfold flowLambda
    field_simp
  have h1 : flowS L b ^ 3 * (c₀ * entryJ L) ≤ continuumC4 * flowV L b ^ 2 := by
    calc _ ≤ flowS L b ^ 3 * flowLambda L b := by gcongr
      _ = _ := by rw [mul_comm]; exact hdef
  have h2 : flowV L b ^ 2 ≤ 16 * M ^ 4 := by
    calc flowV L b ^ 2 ≤ ((2 * M) ^ 2) ^ 2 := pow_le_pow_left₀ hVpos.le hV4 2
      _ = 16 * M ^ 4 := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
  rw [hj] at h1
  have h3 : flowS L b ^ 3 * c₀ ≤ continuumC4 * (16 * M ^ 4) * (rangeCount L : ℝ) := by
    have h4 : flowS L b ^ 3 * (c₀ * (rangeCount L : ℝ)⁻¹) * (rangeCount L : ℝ) =
        flowS L b ^ 3 * c₀ := by field_simp
    calc flowS L b ^ 3 * c₀ = flowS L b ^ 3 * (c₀ * (rangeCount L : ℝ)⁻¹) * (rangeCount L : ℝ) :=
          h4.symm
      _ ≤ continuumC4 * flowV L b ^ 2 * (rangeCount L : ℝ) := by gcongr
      _ ≤ _ := by gcongr
  linarith

private theorem atom_real_bound {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hc₀ : 0 < c₀) (hist : EntryHistory L δ M c₀ K K' T) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β)
    (hT : flowTime L β ≤ T)
    (hSmono : ∀ b0 : ℝ≥0, b0 ≤ β → entryS0 L ≤ flowTime L b0 → flowS L β ≤ flowS L b0)
    (hwinV : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ T → 1 / 2 ≤ (b : ℝ) ∧ (b : ℝ) ^ 2 * flowG L b ^ 2 ≤ flowV L b)
    {p : ℝ} (hp : 3 < p) (hlog : 1 / (p - 3) ≤ Real.log (rangeCount L)) :
    corrLength L β ^ 6 / chiReal L β ^ p ≤ continuumC4 * (16 * M ^ 4) / c₀ := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨b0, hb0h, hb0β, hb0t⟩ := Auxiliary269.exists_entry_time hL hβ hs
  set b : ℝ≥0 := b0.toNNReal with hbdef
  have hbc : (b : ℝ) = b0 := Real.coe_toNNReal b0 (by linarith)
  have hble : b ≤ β := Real.toNNReal_le_iff_le_coe.2 hb0β
  have hb_sub : (b : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hble) hβ
  have htime : flowTime L b = entryS0 L := by rw [hbc]; exact hb0t
  have hs0 : 0 ≤ entryS0 L := sq_nonneg _
  have hsT : entryS0 L ≤ T := hs.trans hT
  obtain ⟨hb12, hV⟩ := hwinV b hb_sub (by rw [htime]; linarith) (by rw [htime]; exact hsT)
  have hS3 := entry_S_cube hL hc₀ hist hb_sub htime hsT hb12 hV
  have hSβ : flowS L β ≤ flowS L b := hSmono b hble htime.ge
  have hS3' : flowS L β ^ 3 ≤ flowS L b ^ 3 :=
    pow_le_pow_left₀ (flowS_nonneg L β) hSβ 3
  have hχ := chiReal_pos hβ'
  have hxi : corrLength L β ^ 6 = flowS L β ^ 3 * chiReal L β ^ 3 := by
    have h2 : corrLength L β ^ 2 = flowS L β * chiReal L β := by
      rw [corrLength_sq]
      unfold flowS
      field_simp
    calc corrLength L β ^ 6 = (corrLength L β ^ 2) ^ 3 := by ring
      _ = _ := by rw [h2]; ring
  have hchi : chiReal L β ^ p = chiReal L β ^ 3 * chiReal L β ^ (p - 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hχ]
    congr 1
    push_cast
    ring
  have hexp : Real.exp (entryS0 L) ≤ chiReal L β := by
    rw [← exp_flowTime hβ']
    exact Real.exp_le_exp.2 hs
  have hexp2 : Real.exp ((p - 3) * entryS0 L) ≤ chiReal L β ^ (p - 3) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hexp (by linarith)
  have hpos2 : 0 < Real.exp ((p - 3) * entryS0 L) := Real.exp_pos _
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have key : (rangeCount L : ℝ) / Real.exp ((p - 3) * entryS0 L) ≤ 1 := by
    rw [div_le_one hpos2]
    calc (rangeCount L : ℝ) = Real.exp (Real.log (rangeCount L)) := (Real.exp_log hD).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        set x := Real.log (rangeCount L) with hx
        have hp3 : 0 < p - 3 := by linarith
        have h1 : 1 ≤ (p - 3) * x := by
          rwa [div_le_iff₀ hp3, mul_comm] at hlog
        have hx0 : 0 ≤ x := by
          have : 0 < 1 / (p - 3) := by positivity
          linarith
        rw [entryS0_eq]
        nlinarith [mul_nonneg hx0 (sq_nonneg x), sq_nonneg (x - 1), hx0]
  have hKc : 0 ≤ continuumC4 * (16 * M ^ 4) / c₀ := by
    have : 0 < continuumC4 := by unfold continuumC4; positivity
    positivity
  have hq : 0 < chiReal L β ^ (p - 3) := Real.rpow_pos_of_pos hχ _
  have heq : corrLength L β ^ 6 / chiReal L β ^ p = flowS L β ^ 3 / chiReal L β ^ (p - 3) := by
    rw [hxi, hchi]
    field_simp
  rw [heq]
  calc flowS L β ^ 3 / chiReal L β ^ (p - 3)
      ≤ flowS L b ^ 3 / Real.exp ((p - 3) * entryS0 L) := by
        exact div_le_div₀ (pow_nonneg (flowS_nonneg L b) 3) hS3' hpos2 hexp2
    _ ≤ (continuumC4 * (16 * M ^ 4) / c₀ * (rangeCount L : ℝ)) / Real.exp ((p - 3) * entryS0 L) := by
        gcongr
    _ = continuumC4 * (16 * M ^ 4) / c₀ * ((rangeCount L : ℝ) / Real.exp ((p - 3) * entryS0 L)) := by
        ring
    _ ≤ continuumC4 * (16 * M ^ 4) / c₀ * 1 := by gcongr
    _ = _ := mul_one _

end Auxiliary336

set_option linter.unusedVariables false in
/-- The suprema start at one fixed entry time. The additional premises spell out the coarse norm and
early scale data. -/
theorem two_point_fourier_energy_feedback_of_inputs
    (h_smoothed_endpoint_weak_feedback : ∀ (Cb Ce : ℝ) (hCe : 0 < Ce)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryEarlyG Cb L → EntryWeakThreeHalves Cb Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ βe : ℝ≥0, βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
        flowTime L βe ≤ entryS0 L →
        (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
          flowS L b₂ ≤ flowS L b₁) →
        (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
          1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
          c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
      let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
        let J := 1 + ⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)
        let H := Real.log (1 / flowLambda L β)
        (⨆ b : Past, (latticeWeakNorm L b.1 (3 / 2)
            (fun x => ∑' y, interaction L y * normalizedTwoPoint L b.1 (x - y))) ^ 3) ≤
          ENNReal.ofReal C * (1 + ENNReal.ofReal (H ^ 4) * J))
    (h_stopped_scale_window : ∀
        (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
    (Cb Ce : ℝ) (hCe : 0 < Ce)
    (p : ℝ) (hp : 3 < p) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryEarlyG Cb L → EntryWeakThreeHalves Cb Ce L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βe : ℝ≥0, βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
      let J := 1 + ⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)
      let H := Real.log (1 / flowLambda L β)
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
        ENNReal.ofReal Cₚ * (1 + ENNReal.ofReal (H ^ 4) * J) := by
  obtain ⟨C₁, hC₁, L₁, hweak⟩ :=
    h_smoothed_endpoint_weak_feedback Cb Ce hCe δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₂, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  have hev : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ 1 / (p - 3) ≤ Real.log (rangeCount L) :=
    (eventually_ge_atTop 1).and (tendsto_log_rangeCount.eventually_ge_atTop _)
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 hev
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hKat0 : 0 < continuumC4 * (16 * M ^ 4) / c₀ + 1 := by positivity
  have hIC := Auxiliary336.interpConst_nonneg hp
  refine ⟨2 ^ (p - 1) * ((continuumC4 * (16 * M ^ 4) / c₀ + 1) +
      2 ^ p * Auxiliary336.interpConst p ^ (p - 1) * C₁), by positivity, max (max L₁ L₂) L₃, ?_⟩
  intro L hL T hist hG hW β hβ hs hT βe hβe h4 h5 hmono hbd Past J H
  have hLw1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLw2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLw3 : L₃ ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hL1, hlog⟩ := hL₃ L hLw3
  have hs0 : 0 ≤ entryS0 L := sq_nonneg _
  have hw : (⨆ b : Past, (latticeWeakNorm L b.1 (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L b.1 (x - y))) ^ 3) ≤
      ENNReal.ofReal C₁ * (1 + ENNReal.ofReal (H ^ 4) * J) :=
    hweak L hLw1 T hist hG hW β hβ hs hT βe hβe h4 h5 hmono hbd
  obtain ⟨-, hp2, hp3⟩ := hwin L hLw2 T hist
  have hβ2 : (β : ℝ) ≤ 2 := (hp3 β hβ (by linarith) hT).2.1
  have hSmono : ∀ b0 : ℝ≥0, b0 ≤ β → entryS0 L ≤ flowTime L b0 → flowS L β ≤ flowS L b0 :=
    fun b0 hb0 hs0' => ((hp2 β hβ hs hT).2.2.1 b0 hb0 hs0').2.2.1
  have hwinV : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ T → 1 / 2 ≤ (b : ℝ) ∧ (b : ℝ) ^ 2 * flowG L b ^ 2 ≤ flowV L b :=
    fun b hb h1 h2 => ⟨(hp3 b hb h1 h2).1, (hp3 b hb h1 h2).2.2.2.2.1⟩
  have hKat := Auxiliary336.atom_real_bound hL1 hc₀ hist hβ hs hT hSmono hwinV hp hlog
  rcases (corrLength_nonneg L β).eq_or_lt with h0 | hξ
  · have hν : nuMeasure L β = 0 := by rw [nuMeasure, ← h0]; simp
    refine ⟨by rw [hν]; exact integrable_zero_measure, ?_⟩
    rw [hν]
    simp
  obtain ⟨hint, hle⟩ := Auxiliary336.phi_rpow_integral_le hβ (p := p) (by linarith)
  refine ⟨hint, hle.trans ?_⟩
  set Ω : ℝ≥0∞ := 1 + ENNReal.ofReal (H ^ 4) * J with hΩ
  have hΩ1 : 1 ≤ Ω := le_self_add
  have hN : latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ^ 3 ≤
      ENNReal.ofReal C₁ * Ω :=
    (le_iSup (fun b : Past => (latticeWeakNorm L b.1 (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L b.1 (x - y))) ^ 3)
      ⟨β, hβe, le_rfl⟩).trans hw
  have hnorm := Auxiliary336.phi_norm_pow_le hβ hξ hp hβ2
    (Kat := continuumC4 * (16 * M ^ 4) / c₀ + 1) (hKat.trans (le_add_of_nonneg_right zero_le_one))
  set Kat : ℝ := continuumC4 * (16 * M ^ 4) / c₀ + 1 with hKatdef
  have hA0 : 0 ≤ 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hIC _)
  have h2 : ((2 : ℝ≥0∞)) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ p - 1)]
    simp
  have e : ENNReal.ofReal (2 ^ (p - 1) * (Kat + 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) * C₁)) =
      ENNReal.ofReal (2 ^ (p - 1)) * (ENNReal.ofReal Kat +
        ENNReal.ofReal (2 ^ p * Auxiliary336.interpConst p ^ (p - 1)) * ENNReal.ofReal C₁) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hKat0.le
      (mul_nonneg hA0 hC₁.le), ENNReal.ofReal_mul hA0]
  calc _ ≤ _ := hnorm
    _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal Kat * Ω +
        ENNReal.ofReal (2 ^ p * Auxiliary336.interpConst p ^ (p - 1)) * (ENNReal.ofReal C₁ * Ω)) := by
        gcongr
        · exact le_mul_of_one_le_right' hΩ1
    _ = _ := by
        rw [h2, e]
        ring

end Z6

end
