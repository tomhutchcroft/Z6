/-
Copyright (c) 2026 Tom Hutchcroft. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hutchcroft
-/
module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

/-! # Future wired seed pair comparison -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false

/-- Conditional assembly from sequential coupling, mean mass, and mass error. -/
theorem future_wired_seed_pair_comparison_of_inputs
    (h_future_wired_seed_tuple_domination :
      ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
        (hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
      let single := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
      let scale := fun (A B : Finset Site) =>
        susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
      ∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
        (∀ u v : Site,
          scale A B * seedLaw {q | u ∈ merged A B q ∧ v ∈ merged B A q ∧
            merged A B q ≠ merged B A q} ≤
            scale A B * futureJoinProb L βs βt A u * futureJoinProb L βs βt B v) ∧
        ∀ (i j : ℕ) (u : Fin i → Site) (v : Fin j → Site),
          scale A B * seedLaw {q | (∀ a, u a ∈ merged A B q) ∧
            (∀ b, v b ∈ merged B A q) ∧ merged A B q ≠ merged B A q} ≤
            scale A B * seedLaw {q | ∀ a, u a ∈ single A q} *
              seedLaw {q | ∀ b, v b ∈ single B q})
    (h_future_distinct_seed_mean_mass :
      ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
        (hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
      let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
      let scale := fun (A B : Finset Site) =>
        susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
      let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
        rootBracket L βs (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
      let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
        E (fun A B => finLift (fun A' => finLift (f A') B) A)
      let lower := fun A B => scale A B *
        ∫⁻ q in {q | merged A B q ≠ merged B A q},
          ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
      pairFin lower = ENNReal.ofReal (flowG L βt / flowG L βs))
    (h_future_seed_pair_mass_error :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        let Site := Fin 6 → ℤ
        let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
        let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
        let scale := fun (A B : Finset Site) =>
          susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
        let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L βs (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
        let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
          E (fun A B => finLift (fun A' => finLift (f A') B) A)
        let lower := fun A B => scale A B *
          ∫⁻ q in {q | merged A B q ≠ merged B A q},
            ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
        let upper := fun A B => seedSpatialMoment L βs βt 0 A * seedSpatialMoment L βs βt 0 B
        let h := flowTime L βt - flowTime L βs
        pairFin upper < ⊤ ∧ pairFin lower < ⊤ ∧
        pairFin (fun A B => upper A B - lower A B) ≤
          ENNReal.ofReal (C * (h + h ^ 2) * flowLambda L βs / (flowG L βs ^ (3 / 2 : ℝ))))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  (∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    let Site := Fin 6 → ℤ
    let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
    let single := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
    let scale := fun (A B : Finset Site) =>
      susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L βs (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
    let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
      E (fun A B => finLift (fun A' => finLift (f A') B) A)
    let lower := fun A B => scale A B *
      ∫⁻ q in {q | merged A B q ≠ merged B A q},
        ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
    (∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ u v : Site,
        scale A B * seedLaw {q | u ∈ merged A B q ∧ v ∈ merged B A q ∧
          merged A B q ≠ merged B A q} ≤
          scale A B * futureJoinProb L βs βt A u * futureJoinProb L βs βt B v) ∧
      ∀ (i j : ℕ) (u : Fin i → Site) (v : Fin j → Site),
        scale A B * seedLaw {q | (∀ a, u a ∈ merged A B q) ∧
          (∀ b, v b ∈ merged B A q) ∧ merged A B q ≠ merged B A q} ≤
          scale A B * seedLaw {q | ∀ a, u a ∈ single A q} *
            seedLaw {q | ∀ b, v b ∈ single B q}) ∧
    pairFin lower = ENNReal.ofReal (flowG L βt / flowG L βs)) ∧
  (∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
    let Site := Fin 6 → ℤ
    let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
    let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
    let scale := fun (A B : Finset Site) =>
      susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L βs (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
    let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
      E (fun A B => finLift (fun A' => finLift (f A') B) A)
    let lower := fun A B => scale A B *
      ∫⁻ q in {q | merged A B q ≠ merged B A q},
        ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
    let upper := fun A B => seedSpatialMoment L βs βt 0 A * seedSpatialMoment L βs βt 0 B
    let h := flowTime L βt - flowTime L βs
    pairFin upper < ⊤ ∧ pairFin lower < ⊤ ∧
    pairFin (fun A B => upper A B - lower A B) ≤
      ENNReal.ofReal (C * (h + h ^ 2) * flowLambda L βs / (flowG L βs ^ (3 / 2 : ℝ)))) := by
  constructor
  · intro L hL βs βt hst hβt
    exact ⟨h_future_wired_seed_tuple_domination L hL βs βt hst hβt,
      h_future_distinct_seed_mean_mass L hL βs βt hst hβt⟩
  · exact h_future_seed_pair_mass_error δ M c₀ K K' hc₀ hc₀1

end Z6

end
