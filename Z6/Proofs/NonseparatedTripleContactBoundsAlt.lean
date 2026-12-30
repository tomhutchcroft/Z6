module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
public import Z6.Defs.Sec2
public import Z6.Foundations.Rerooting
public import Z6.Foundations.FlowVariables
import Z6.Proofs.NonseparatedTripleContactBoundsAux
import Z6.Proofs.NonseparatedTripleContactBoundsAltAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Foundations.FlowVariables

/-! # Bounds for the non-separated part of the triple contact count -/

public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

open Auxiliary1012 Auxiliary2367

set_option linter.unusedVariables false in
/-- At z = y the minimum has its right limit 1. Averaging the two-time clocks is as in the setup. -/
theorem nonseparated_triple_contact_bounds_of_inputs_v2
    (h_separated_triple_contact_initial_value : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          (∀ A : Finset (Fin 6 → ℤ),
            let marks := Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal))
            cap A.card = ENNReal.ofReal M₀ * marks {n | ∃ i : A, 0 < n i}) ∧
          h βy = 0 ∧ ∀ b ∈ Set.Icc βy β, separated b ≤ total b ∧ ns b + separated b = total b ∧ total b < ⊤)
    (h_earlier_cluster_contact_exposure_tail : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          ∀ b ∈ Set.Icc βy β,
            let z := chiReal L b
            let Gz := flowG L b
            let Δ := (b : ℝ) - βy
            let selected (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
              (∫⁻ p, let A := cluster (late p) 0
                     ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                       ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                         ∑' u : A, ∑' v : (B : Set (Fin 6 → ℤ)),
                           ENNReal.ofReal (interaction L (v.1 - u.1)) * F (cluster p.1 u) B
                ∂joint b) / ENNReal.ofReal (Gz * z ^ 2)
            (∀ (F : Set (Fin 6 → ℤ) → ℝ≥0∞), (∀ (x : Fin 6 → ℤ) A, F ((· + x) '' A) = F A) →
              ∀ R : ℝ, 0 < R →
                selected (fun C B => if ENNReal.ofReal R < mergeRate L C B then F C else 0) ≤
                  ENNReal.ofReal ((1 + Δ*z) / (Gz*z) * Real.exp (-Δ*R)) *
                    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L βy) ∧
            ∀ a : ℝ, 0 < a →
              selected (fun C B => if ENNReal.ofReal (a*Gz*z) < mergeRate L C B then 1 else 0) ≤
                ENNReal.ofReal (2 * Gz⁻¹ ^ 2 * Real.exp (-(a/2) * (z/y-1))))
    (h_pair_contact_interpolation_bounds : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ (C₁ C₂ : ℕ → ℝ → ℝ) (C₃ : ℕ → ℕ → ℝ),
      ∀ (j r N : ℕ), 1 ≤ j → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let d := flowLambda L β
          pair (fun A C => Y A C ^ j) ≤ ENNReal.ofReal (C₁ j ε * d ^ (1 - ε)) ∧
            pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (C₂ r ε * d ^ (1 - ε)) ∧
            ∀ a : ℝ, 0 < a →
              pair (fun A C => if ENNReal.ofReal (d ^ (-a)) < max (Z A) (Z C) then
                Y A C ^ j else 0) ≤ ENNReal.ofReal (C₃ j N * d ^ (a * N)))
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
(h_pair_normalized_contact_moment_on_history : ∀ (j : ℕ) (hj : 1 ≤ j)
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀),
    ∃ K₁ > (0 : ℝ), ∃ C₁ : ℝ, ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b jₕ : ℝ), a ≤ b → 0 < jₕ → jₕ < j₀ →
      1 + b ≤ jₕ ^ (-K₀) →
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / jₕ) ≤ flowTime L β →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        pair (fun A C => Y A C ^ j) ≤
          ENNReal.ofReal (C₁ * flowB L β ^ j) *
            (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          (∀ b ∈ Set.Icc βy β, let z := chiReal L b
            ns b ≤ ENNReal.ofReal (C * d ^ (1 - 1/500 : ℝ) *
              (if z = y then 1 else min 1 (d ^ (-ι₀) * y / (z-y))))) ∧
          ns β ≤ ENNReal.ofReal (C * d ^ (1 + 2*κ - ι₀)) := by
  obtain ⟨N₀, hsetup⟩ := h_separated_triple_contact_initial_value δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨N₁, hexp⟩ := h_earlier_cluster_contact_exposure_tail δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₁, _, _, hinterp⟩ := h_pair_contact_interpolation_bounds δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨N₂, hp₂⟩ := hinterp 2 0 0 (by decide) (1/500) (by norm_num)
  obtain ⟨N₄, hp₄⟩ := hinterp 4 0 0 (by decide) (1/500) (by norm_num)
  obtain ⟨c, hc, _, _, _, _, _, _, Nw, hw⟩ :=
    h_stopped_scale_window (2 * k) 1 (by norm_num [k]) zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨K₁, hK₁, Cq, j₀, hj₀, h51⟩ :=
    h_pair_normalized_contact_moment_on_history 1501 (by norm_num) 1 le_rfl
  let c' := min c (1/2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  obtain ⟨Ns, hs⟩ := small (c₀ := c₀) hc'
  let Kz := max (K' 3003) 0
  let Kq := max Cq 0 * (max M 0) ^ 1501 * (1 + c₀⁻¹) ^ (1 / 2 : ℝ) * (1 + Kz) ^ (1 / 2 : ℝ)
  have hKq : 0 ≤ Kq := by positivity
  let B := max (12 + Kq) (max (C₁ 2 (1/500)) (C₁ 4 (1/500)))
  have hB : 0 < B := (by linarith : 0 < 12 + Kq).trans_le (le_max_left _ _)
  let D := 2 / c₀
  have hD : 0 < D := by unfold D; positivity
  let P := B * D ^ e₁
  have hP : 0 < P := mul_pos hB (Real.rpow_pos_of_pos hD _)
  refine ⟨2 * budget P, by unfold budget; positivity, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁, eventually_ge_atTop N₂,
    eventually_ge_atTop N₄, eventually_ge_atTop Nw, eventually_ge_atTop 1,
    eventually_ge_atTop Ns, eventually_margin hK₁ hj₀.1] with L hL₀ hL₁ hL₂ hL₄ hLw hL hLs
    ⟨hjp, hjlt, hjb, hjm⟩
  intro T H β hβ ht hT d κ ι₀ x y βy hyβ hy joint late triples count separated total ns
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hbp, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ ht hT
  have hd : 0 < d := flowLambda_pos hL (by linarith only [hbp]) hβ'
  obtain ⟨hd1, hdk, hsmall⟩ := hs L hLs d hd hdj
  have hx : 0 < x := chiReal_pos hβ'
  have hy' : 0 < y := mul_pos hx (Real.rpow_pos_of_pos hd _)
  have hS := Auxiliary269.one_le_entryS0 hL
  obtain ⟨_, hpost, hfull⟩ := hw L hLw T H
  obtain ⟨_, _, hmono, hwin, ⟨_, _, hstart, htime⟩⟩ := hpost β hβ ht hT
  have hgβ : c * d ^ (0.287 : ℝ) ≤ flowG L β :=
    (hfull β hβ (by linarith only [ht, hS]) hT).2.2.2.1
  have hgap : flowTime L β - flowTime L βy = k * Real.log (1 / d) := by
    change Real.log x - Real.log (chiReal L βy) = _
    rw [hy, show y = x * d ^ k from rfl,
      Real.log_mul hx.ne' (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hd,
      one_div, Real.log_inv]
    ring
  have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd hd1)
  have hkl : 0 ≤ k * Real.log (1 / d) := mul_nonneg (by norm_num [k]) hlog
  have h34 : 3 * entryS0 L / 4 ≤ flowTime L βy := by
    linarith only [hstart, htime, hgap, ht]
  have hyhalf : entryS0 L / 2 ≤ flowTime L βy := by linarith only [h34, hS]
  have hD2 : 2 ≤ D := (le_div_iff₀ hc₀).mpr (by linarith only [hc₀₁])
  have split := (hsetup L hL₀ T H β hβ ht hT βy hyβ hy).2.2
  have exposure := hexp L hL₁ T H β hβ ht hT βy hyβ hy
  have point (b : ℝ≥0) (hb : b ∈ Icc βy β) :
      y ≤ chiReal L b ∧ ns b ≤ ENNReal.ofReal (P * d ^ e₁) ∧
      (y < chiReal L b → ns b ≤ ENNReal.ofReal
        (budget P * d * (d ^ (-i₀) * y / (chiReal L b - y)))) := by
    have hb' := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
    have hb₀ := Auxiliary269.time_mono hb.1 (susceptibility_lt_top hb').ne
    have hbT := (Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans hT
    have hbhalf := hyhalf.trans hb₀
    have hdb : flowLambda L b ≤ 2 * d :=
      (hwin b hb.2 (by linarith only [hgap, hb₀, hkl])).1
    have hyz : y ≤ chiReal L b := by
      rw [← hy, chiReal_coe, chiReal_coe]
      exact ENNReal.toReal_mono (susceptibility_lt_top hb').ne (susceptibility_mono L hb.1)
    have hzx : chiReal L b ≤ x := by
      unfold x
      rw [chiReal_coe, chiReal_coe]
      exact ENNReal.toReal_mono (susceptibility_lt_top hβ).ne (susceptibility_mono L hb.2)
    obtain ⟨hbpos, _, _, _, _, ⟨_, hfin, heq, hle, _⟩, _⟩ := hfull b hb' hbhalf hbT
    have hfirst : pair L b 1 ≤ ENNReal.ofReal (12 * d) := by
      apply first_moment hdb
      · simpa only [pair, mass, normW, den, pow_one] using hfin
      · simpa only [pair, mass, normW, den, pow_one] using heq.symm.trans_le hle
    have hm : c' * d ≤ flowG L b ∧ pair L b 2 ≤ ENNReal.ofReal (P * d ^ e₁) ∧
        pair L b 4 ≤ ENNReal.ofReal (P * d ^ e₁) := by
      rcases le_total (flowTime L b) (entryS0 L) with hentry | hlate
      · obtain ⟨hg, _, hj2, hb1, hb2, _, _, hz⟩ := H.2 b hb' hbhalf hentry
        have hbs : (b : ℝ≥0∞) < criticalIntensity L := hb'
        have hq1501 : pair L b 1501 ≤ ENNReal.ofReal Kq := by
          obtain ⟨_, _, _, hprov⟩ := H.1
          obtain ⟨_, _, _, hη, hBM⟩ := hprov (b : ℝ) b.2 (by simpa using hb') hbhalf hbT
          simp only [Real.toNNReal_coe] at hη
          have hWin : ∀ β' : ℝ≥0, ((β' : ℝ≥0∞) < criticalIntensity L ∧
              flowTime L β' ∈ Set.Icc (entryS0 L / 2) (entryS0 L)) →
              1 / 2 ≤ (β' : ℝ) ∧ (β' : ℝ) ≤ 2 := by
            intro β' hβ'
            obtain ⟨_, _, _, hβ1, hβ2, _⟩ := H.2 β' hβ'.1 hβ'.2.1 hβ'.2.2
            exact ⟨hβ1, by linarith only [hβ2]⟩
          have hmarg : entryS0 L / 2 + K₁ * Real.log (1 / jh j₀ L) ≤ flowTime L b := by
            linarith only [hjm, h34, hb₀]
          have hD51 := h51 L hL (entryS0 L / 2) (entryS0 L) (jh j₀ L)
            (by linarith only [hS]) hjp hjlt hjb hWin b ⟨hb', hbhalf, hentry⟩ hmarg
          have hBnn : 0 ≤ flowB L b := div_nonneg (Real.sqrt_nonneg _) (by linarith only [hg])
          have hBM' : flowB L b ≤ max M 0 := hBM.trans (le_max_left _ _)
          have hX : Cq * flowB L b ^ 1501 ≤ max Cq 0 * (max M 0) ^ 1501 :=
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hBnn _)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBM' _) (le_max_right _ _))
          have hη' : eta1 L b ≤ ENNReal.ofReal c₀⁻¹ := by
            refine (le_self_add.trans le_self_add).trans (hη.trans (ENNReal.ofReal_le_ofReal ?_))
            exact hj2.trans (mul_le_of_le_one_right (inv_nonneg.mpr hc₀.le)
              (Auxiliary521.entryJ_lt_one hL).le)
          have hz' := volumeBiased_pow_le hbs 3003 (by norm_num)
            ((hz 3003 (by norm_num)).trans (le_max_left _ _) : _ ≤ Kz)
          exact q_bound (X' := max Cq 0 * (max M 0) ^ 1501) hD51 hX (by positivity) hη' hz'
            (inv_nonneg.mpr hc₀.le) (le_max_right _ _)
        have hDge : 1 ≤ D ^ e₁ :=
          Real.one_le_rpow (by linarith only [hD2]) (by norm_num [e₁])
        have hup : ENNReal.ofReal ((12 + Kq) * d ^ e₁) ≤ ENNReal.ofReal (P * d ^ e₁) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_mul_of_one_le_right hB.le hDge))
            (Real.rpow_nonneg hd.le _))
        exact ⟨(mul_le_of_le_one_right hc'.le hd1).trans ((min_le_right _ _).trans hg),
          (pair_r hb' hd hd1 hKq 2 (by norm_num) (by norm_num) (by norm_num [e₁])
            (by norm_num [e₁]) hfirst hq1501).trans hup,
          (pair_r hb' hd hd1 hKq 4 (by norm_num) (by norm_num) (by norm_num [e₁])
            (by norm_num [e₁]) hfirst hq1501).trans hup⟩
      · have hlow : c' * d ≤ flowG L β := by
          refine le_trans ?_ hgβ
          exact mul_le_mul (min_le_left _ _) (Real.self_le_rpow_of_le_one hd.le hd1
            (by norm_num)) hd.le hc.le
        have hdb' : 0 < flowLambda L b := flowLambda_pos hL
          (by linarith only [hbpos]) (by simpa using hb')
        have hub := hdb.trans (mul_le_mul_of_nonneg_right hD2 hd.le)
        refine ⟨hlow.trans (hmono b hb.2 hlate).1, ?_, ?_⟩
        · exact (hp₂ L hL₂ T H b hb' hlate hbT).1.trans
            (transfer hD hd ((le_max_left _ _).trans (le_max_right (12 + Kq) _)) hB hdb'.le hub)
        · exact (hp₄ L hL₄ T H b hb' hlate hbT).1.trans
            (transfer hD hd ((le_max_right _ _).trans (le_max_right (12 + Kq) _)) hB hdb'.le hub)
    have hg := (mul_pos hc' hd).trans_le hm.1
    refine ⟨hyz, (coarse hb.1 hb' hg (hy'.trans_le hyz) (split b hb).2.1).trans hm.2.1, ?_⟩
    intro hlt
    have hfour := hm.2.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hP.le (Real.rpow_le_one hd.le hd1 (by norm_num [e₁]))))
    exact fine hb.1 hb' hd hd1 hc' hP hx rfl hlt hzx hm.1 hsmall hfirst hfour (exposure b hb).2
  constructor
  · intro b hb
    obtain ⟨hyz, hcoarse, hfine⟩ := point b hb
    exact uniform hd hd1 hP hy' hyz hcoarse hfine
  · obtain ⟨hyx, hend⟩ := endpoint hd hx hP (y := y) rfl hdk
    exact ((point β ⟨hyβ, le_rfl⟩).2.2 hyx).trans (ENNReal.ofReal_le_ofReal hend)

end Z6
