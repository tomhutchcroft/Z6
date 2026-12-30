module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Clock entry: reciprocal coupling and the log window

The reciprocal comparison comes from the stopped scale window with an intermediate-value point at
time `s₀`; the time-minus-log bounds are deterministic.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary642

theorem mono_aux {A C D s : ℝ} (hC : 1 ≤ C) (hD : 0 < D) (hs : 0 ≤ s) (hAD : A < D + s) :
    StrictMonoOn (fun t : ℝ => t - A * Real.log (C * (D + t))) (Set.Ici s) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hC0 : 0 < C := by linarith
  have hx0 : 0 < D + x := by linarith
  have hy0 : 0 < D + y := by linarith
  have hlogle : Real.log (C * (D + y)) - Real.log (C * (D + x)) ≤ (y - x) / (D + x) := by
    rw [← Real.log_div (mul_pos hC0 hy0).ne' (mul_pos hC0 hx0).ne']
    have h1 : C * (D + y) / (C * (D + x)) = (D + y) / (D + x) := by
      field_simp
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have h3 : (D + y) / (D + x) - 1 = (y - x) / (D + x) := by
      field_simp
      ring
    linarith
  have hlogge : 0 ≤ Real.log (C * (D + y)) - Real.log (C * (D + x)) :=
    sub_nonneg.2 (Real.log_le_log (mul_pos hC0 hx0)
      (mul_le_mul_of_nonneg_left (by linarith) hC0.le))
  show x - A * Real.log (C * (D + x)) < y - A * Real.log (C * (D + y))
  rcases le_total A 0 with hA | hA
  · nlinarith [mul_nonneg (neg_nonneg.2 hA) hlogge]
  · have h4 := mul_le_mul_of_nonneg_left hlogle hA
    have h5 : A * ((y - x) / (D + x)) < y - x := by
      rw [← mul_div_assoc, div_lt_iff₀ hx0]
      nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 (show A < D + x by linarith))]
    nlinarith

theorem lower_aux {A C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hlarge : 2 * max A 0 * (|Real.log C| + 3) < 1 + Real.log D) :
    (1 + Real.log D) ^ 2 / 2 <
      (1 + Real.log D) ^ 2 - A * Real.log (C * (D + (1 + Real.log D) ^ 2)) := by
  have hC0 : 0 < C := by linarith
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  set R := 1 + Real.log D with hR
  have hR1 : 1 ≤ R := by linarith
  have hDR : 0 < D + R ^ 2 := by positivity
  have hone : 1 ≤ C * (D + R ^ 2) := by
    have : 1 ≤ D + R ^ 2 := by nlinarith
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (C * (D + R ^ 2)) := Real.log_nonneg hone
  have hAle : A * Real.log (C * (D + R ^ 2)) ≤ max A 0 * Real.log (C * (D + R ^ 2)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nonneg
  have h1 : D + R ^ 2 ≤ D * (1 + R) ^ 2 := by nlinarith
  have hl1 : Real.log (D + R ^ 2) ≤ Real.log D + 2 * Real.log (1 + R) := by
    calc Real.log (D + R ^ 2) ≤ Real.log (D * (1 + R) ^ 2) := Real.log_le_log hDR h1
      _ = Real.log D + 2 * Real.log (1 + R) := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
        norm_num
  have hl2 : Real.log (1 + R) ≤ R := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + R by linarith)
    linarith
  have hlogbound : Real.log (C * (D + R ^ 2)) ≤ (|Real.log C| + 3) * R := by
    rw [Real.log_mul hC0.ne' hDR.ne']
    have := le_abs_self (Real.log C)
    have := abs_nonneg (Real.log C)
    nlinarith
  have hmax : 0 ≤ max A 0 := le_max_right _ _
  have h6 : max A 0 * Real.log (C * (D + R ^ 2)) ≤ max A 0 * ((|Real.log C| + 3) * R) :=
    mul_le_mul_of_nonneg_left hlogbound hmax
  have h7 : max A 0 * ((|Real.log C| + 3) * R) < R / 2 * R := by
    have : max A 0 * ((|Real.log C| + 3) * R) = (max A 0 * (|Real.log C| + 3)) * R := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  nlinarith

theorem rangeCount_ge (L : ℕ) : L ≤ rangeCount L := by
  have := Nat.le_self_pow (by norm_num : (6 : ℕ) ≠ 0) (2 * L + 1)
  unfold rangeCount
  omega

end Auxiliary642

set_option linter.unusedVariables false in
/-- The comparison holds on the stop, and the deterministic time-minus-log bound holds on the whole
real half-line from s₀ using s₀ = (1 + log D_L)². -/
theorem clock_entry_reciprocal_coupling_and_log_window_of_inputs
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
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ A : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let timeMinusLog (t : ℝ) := t - A * Real.log (C * ((rangeCount L : ℝ) + t))
      StrictMonoOn timeMinusLog (Set.Ici (entryS0 L)) ∧
      (∀ t : ℝ, entryS0 L ≤ t → entryS0 L / 2 < timeMinusLog t) ∧
      ∀ T : ℝ, EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          0 < flowLambda L β ∧
          (flowLambda L β)⁻¹ ≤ C * ((rangeCount L : ℝ) + flowTime L β) := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₁, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  have hcinv : 1 ≤ c₀⁻¹ := one_le_inv₀ hc₀ |>.2 hc₀₁
  refine ⟨c₀⁻¹ + |21 / 2 + δ|, by positivity, ?_⟩
  intro A
  set C : ℝ := c₀⁻¹ + |21 / 2 + δ| with hCdef
  have hC1 : 1 ≤ C := by
    have := abs_nonneg (21 / 2 + δ)
    linarith
  refine ⟨max (max L₁ 1) ⌈Real.exp (2 * max A 0 * (|Real.log C| + 3))⌉₊, ?_⟩
  intro L hL
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL2 : 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL3 : Real.exp (2 * max A 0 * (|Real.log C| + 3)) ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hDpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL2
  have hD1 : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL2
  have hLD : (L : ℝ) ≤ rangeCount L := by exact_mod_cast Auxiliary642.rangeCount_ge L
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL2
  have hlarge : 2 * max A 0 * (|Real.log C| + 3) < 1 + Real.log (rangeCount L) := by
    have h1 := (Real.le_log_iff_exp_le hLpos).2 hL3
    have h2 := Real.log_le_log hLpos hLD
    linarith
  have hs0 : entryS0 L = (1 + Real.log (rangeCount L)) ^ 2 := entryS0_eq L
  have hs0nn : 0 ≤ entryS0 L := by rw [hs0]; positivity
  have hmax : 0 ≤ max A 0 := le_max_right _ _
  have hX : 0 ≤ |Real.log C| + 3 := by positivity
  have hAlt : A < (rangeCount L : ℝ) + entryS0 L := by
    have hR1 : 1 ≤ 1 + Real.log (rangeCount L) := by
      have := Real.log_nonneg hD1
      linarith
    have h1 : max A 0 ≤ max A 0 * (|Real.log C| + 3) := by
      have := abs_nonneg (Real.log C)
      nlinarith
    have h2 : (1 + Real.log (rangeCount L)) ≤ (1 + Real.log (rangeCount L)) ^ 2 := by nlinarith
    have := le_max_left A 0
    linarith
  have hmono : StrictMonoOn (fun t : ℝ => t - A * Real.log (C * ((rangeCount L : ℝ) + t)))
      (Set.Ici (entryS0 L)) := Auxiliary642.mono_aux hC1 hDpos hs0nn hAlt
  intro f
  refine ⟨hmono, ?_, ?_⟩
  · intro t ht
    have hlow := Auxiliary642.lower_aux (A := A) hC1 hD1 hlarge
    rw [← hs0] at hlow
    have hle := hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    exact lt_of_lt_of_le hlow hle
  · intro T hEH _hstop β hβ hs hT
    obtain ⟨hW1, _, hW3⟩ := hwin L hL1 T hEH
    have hhalfle : entryS0 L / 2 ≤ flowTime L β := by linarith
    obtain ⟨hβhalf, _⟩ := hW3 β hβ hhalfle hT
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hcont : ContinuousOn (flowTime L) (Set.Icc (1 / 2 : ℝ) β) := by
      intro x hx
      have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
      have hxc : ENNReal.ofReal x < criticalIntensity L :=
        (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ'
      exact ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hxpos, hxc⟩).continuousAt.log
        (chiReal_pos hxc).ne').continuousWithinAt
    obtain ⟨b, hb, he⟩ := intermediate_value_Icc hβhalf hcont
      (show entryS0 L ∈ Set.Icc (flowTime L (1 / 2)) (flowTime L β) from
        ⟨((Auxiliary269.flowTime_half_lt hL2).trans_le (Auxiliary269.one_le_entryS0 hL2)).le, hs⟩)
    have hb0 : (0 : ℝ) ≤ b := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hb.1
    let b' : ℝ≥0 := ⟨b, hb0⟩
    have hb'le : b' ≤ β := NNReal.coe_le_coe.1 hb.2
    have hb'c : (b' : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.2 hb'le).trans_lt hβ
    have he' : flowTime L b' = entryS0 L := he
    obtain ⟨_, hlow, _⟩ := hEH.2 b' hb'c (by rw [he']; linarith) he'.le
    have hδ : δ ≤ 1e-5 := hEH.1.2.1
    have hJ : 0 < entryJ L := entryJ_pos hL2
    have hlam0 : 0 < flowLambda L b' := lt_of_lt_of_le (mul_pos hc₀ hJ) hlow
    obtain ⟨hl, hu⟩ := (hW1 b' hb'c he' β hβ hs hT).1
    have hΔ : 0 ≤ flowTime L β - entryS0 L := sub_nonneg.2 hs
    have hinv0 : 0 < (flowLambda L b')⁻¹ := inv_pos.2 hlam0
    have hpos : 0 < (flowLambda L β)⁻¹ := by
      have : 0 ≤ (21 / 2 - δ) * (flowTime L β - entryS0 L) :=
        mul_nonneg (by norm_num at hδ ⊢; linarith) hΔ
      linarith
    refine ⟨inv_pos.1 hpos, ?_⟩
    have hinv : (flowLambda L b')⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) := by
      have := inv_anti₀ (mul_pos hc₀ hJ) hlow
      rwa [entryJ, mul_inv, inv_inv] at this
    have h1 : c₀⁻¹ * (rangeCount L : ℝ) ≤ C * (rangeCount L : ℝ) :=
      mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith [abs_nonneg (21 / 2 + δ)]) hDpos.le
    have h2 : (21 / 2 + δ) * (flowTime L β - entryS0 L) ≤ C * flowTime L β := by
      have a1 : (21 / 2 + δ) * (flowTime L β - entryS0 L) ≤
          |21 / 2 + δ| * (flowTime L β - entryS0 L) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hΔ
      have a2 : |21 / 2 + δ| * (flowTime L β - entryS0 L) ≤ C * flowTime L β := by
        have ht0 : 0 ≤ flowTime L β := by linarith
        have : |21 / 2 + δ| ≤ C := by rw [hCdef]; linarith
        calc |21 / 2 + δ| * (flowTime L β - entryS0 L) ≤ C * (flowTime L β - entryS0 L) :=
              mul_le_mul_of_nonneg_right this hΔ
          _ ≤ C * flowTime L β :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    calc (flowLambda L β)⁻¹ ≤ _ := hu
      _ ≤ C * ((rangeCount L : ℝ) + flowTime L β) := by nlinarith

end Z6

end
