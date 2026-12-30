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
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Stopped scale window

Assembly of the scale comparisons on the stopped interval and its entry history.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem stopped_window_entry_growth {L : ℕ} {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hL : 1 ≤ L) (hc₀ : 0 < c₀) (hcount : c₀⁻¹ ≤ (rangeCount L : ℝ))
    (history : EntryHistory L δ M c₀ K K' T)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hhalf : entryS0 L / 2 ≤ flowTime L β) (hentry : flowTime L β ≤ entryS0 L) :
    (1 / 2 : ℝ) * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β := by
  obtain ⟨hG, hlower, hupper, _⟩ := history.2 β hβ hhalf hentry
  have hlambda_nonneg := (mul_pos hc₀ (entryJ_pos hL)).le.trans hlower
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hlambda_le : flowLambda L β ≤ 1 := hupper.trans (by
    rw [entryJ, ← div_eq_mul_inv, div_le_one hD]
    exact hcount)
  calc
    _ ≤ (1 / 2 : ℝ) * (1 : ℝ) ^ (0.287 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlambda_nonneg hlambda_le (by norm_num)) (by norm_num)
    _ ≤ _ := by simpa using hG

private theorem stopped_window_variance {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hB : (β : ℝ) ≤ flowB L β) :
    (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β := by
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hV := (flowV_pos hsub).le
  rcases eq_or_lt_of_le (flowG_nonneg hsub) with hzero | hG
  · simpa [← hzero] using hV
  have hle : (β : ℝ) * flowG L β ≤ Real.sqrt (flowV L β) := (le_div_iff₀ hG).mp hB
  rw [← mul_pow, ← Real.sq_sqrt hV]
  exact pow_le_pow_left₀ (mul_nonneg β.coe_nonneg hG.le) hle 2

set_option linter.unusedVariables false in
/-- The history includes the entry part from s₀/2, while the reciprocal comparison and post-entry
monotonicity start at s₀. The relative errors use multiplicative exponential factors. -/
theorem stopped_scale_window_of_inputs
    (h_stopped_reciprocal_coupling : ∀
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_stopped_scalar_ratios : ∀
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs))
    (h_stopped_growth_lower_bound : ∀
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_exploration_score : ∀ (L : ℕ) (hL : 1 ≤ L),
        (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
            (Y : List (Bond × Bool) → ℝ),
          let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
            (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
          let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
            insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
          let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
            (T.map fun p => if p.2 = true then
                bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                  (1 - Real.exp (-(b * bondRate L p.1)))
              else -bondRate L p.1).sum
          (∀ ω, next (run ω N) = none) →
          (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
          (∀ ω m e, next (run ω m) = some e →
            ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
          (∃ C, ∀ T, |Y T| ≤ C) →
          ∀ β : ℝ, 0 < β →
            HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
              (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
            ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
            ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
              β⁻¹ ^ 2 *
                ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β)
    (h_stopped_history_comparisons : ∀
        (W : ℝ) (hW : 0 ≤ W) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ Cw > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          ∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε)
    (h_stopped_history_availability : ∀
        (W : ℝ) (hW : 0 ≤ W) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ Ct > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt)) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β)
    (h_stopped_positive_loss_bounds : ∀
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β)
    (h_stopped_range_smallness : ∀
        (a : ℝ) (ha : 0 < a) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a)
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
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
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a) := by
  obtain ⟨Lrec, hrec⟩ := h_stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lrat, hrat⟩ := h_stopped_scalar_ratios δ M c₀ K K' hc₀ hc₀1
  obtain ⟨cg, hcg, Lgrowth, hgrowth⟩ := h_stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cw, hCw, Lcomp, hcomp⟩ := h_stopped_history_comparisons W hW δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Ct, hCt, Lavail, havail⟩ := h_stopped_history_availability W hW δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lloss, hloss⟩ := h_stopped_positive_loss_bounds δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Ca, hCa, Lrange, hrange⟩ := h_stopped_range_smallness a ha δ M c₀ K K' hc₀ hc₀1
  obtain ⟨n, hn⟩ := exists_nat_ge c₀⁻¹
  let c : ℝ := min cg (1 / 2)
  let L₀ := max 1 (max n
    (max Lrec (max Lrat (max Lgrowth (max Lcomp (max Lavail (max Lloss Lrange)))))))
  refine ⟨c, lt_min hcg (by norm_num), Ct, hCt, Cw, hCw, Ca, hCa, L₀, ?_⟩
  intro L hL T history
  simp only [L₀, max_le_iff] at hL
  obtain ⟨hL₁, hnL, hLrec, hLrat, hLgrowth, hLcomp, hLavail, hLloss, hLrange⟩ := hL
  have hnD : n ≤ rangeCount L := by
    have := two_mul_le_rangeCount L
    omega
  have hcount : c₀⁻¹ ≤ (rangeCount L : ℝ) := hn.trans (by exact_mod_cast hnD)
  have hB := (h_exploration_score L hL₁).2
  have havailable := havail L hLavail T history
  have hlambda (β : ℝ≥0) : 0 ≤ flowLambda L β := by
    unfold flowLambda
    exact mul_nonneg (by unfold continuumC4; positivity)
      (div_nonneg (sq_nonneg _) (pow_nonneg (flowS_nonneg L β) _))
  have hpost_growth (β₀ : ℝ≥0) (hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L)
      (hstart : flowTime L β₀ = entryS0 L)
      (βt : ℝ≥0) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
      (hpost : entryS0 L ≤ flowTime L βt) (hT : flowTime L βt ≤ T) :
      let θ₀ := (3 + δ) / (21 / 2 - δ)
      θ₀ < 0.287 ∧
      flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
      c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt := by
    obtain ⟨hθ, hcompare, hlower⟩ :=
      hgrowth L hLgrowth T history β₀ hβ₀ hstart βt hβt hpost hT
    exact ⟨hθ, hcompare, (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (hlambda βt) _)).trans hlower⟩
  refine ⟨?_, ?_, ?_⟩
  · intro β₀ hβ₀ hstart βt hβt hpost hT
    exact ⟨hrec L hLrec T history β₀ hβ₀ hstart βt hβt hpost hT,
      hpost_growth β₀ hβ₀ hstart βt hβt hpost hT⟩
  · intro βt hβt hpost hT
    obtain ⟨hu, hsum, hmono⟩ := hrat L hLrat T history βt hβt hpost hT
    exact ⟨hu, hsum, hmono, hcomp L hLcomp T history βt hβt hpost hT,
      havailable.1 βt hβt hpost hT⟩
  · intro β hβ hhalf hT
    obtain ⟨hβlo, hβhi, htime⟩ := havailable.2 β hβ hhalf hT
    refine ⟨hβlo, hβhi, htime, ?_, stopped_window_variance hβ (hB β hβ),
      hloss L hLloss T history β hβ hhalf hT, hrange L hLrange T history β hβ hhalf hT⟩
    rcases le_or_gt (flowTime L β) (entryS0 L) with hentry | hpost
    · exact (mul_le_mul_of_nonneg_right (min_le_right cg (1 / 2))
        (Real.rpow_nonneg (hlambda β) _)).trans
        (stopped_window_entry_growth hL₁ hc₀ hcount history hβ hhalf hentry)
    · obtain ⟨b₀, hbhalf, hble, hbtime⟩ := Auxiliary269.exists_entry_time hL₁ hβ hpost.le
      let β₀ : ℝ≥0 := ⟨b₀, by linarith⟩
      have hβ₀le : β₀ ≤ β := NNReal.coe_le_coe.mp hble
      have hβ₀ := (ENNReal.coe_le_coe.mpr hβ₀le).trans_lt hβ
      exact (hpost_growth β₀ hβ₀ hbtime β hβ hpost.le hT).2.2

end Z6

end
