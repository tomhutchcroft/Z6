module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Early pivotal tail and small seed estimates

Conditional assembly: the pivotal-tail bounds and the small-seed estimates are specialized to the
early interval; positivity and the intensity range come from the entry window.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary593

theorem pos_of_entry {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hs : entryS0 L / 32 ≤ flowTime L β) :
    0 < β := by
  by_contra h
  have hz : β = 0 := by simpa using h
  have ht : flowTime L (0 : ℝ≥0) = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  rw [hz, ht] at hs
  linarith

theorem range_of_window
    (hcoarse : ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
    ∀ (Klook A : ℝ) (_order : ℕ), 0 ≤ Klook → 0 < A →
    ∃ _Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2))
    (Klook : ℝ) (hK : 0 ≤ Klook) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L → ∀ (βy βx : ℝ≥0),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx →
      entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy →
      1 / 2 ≤ (βy : ℝ) ∧ (βx : ℝ) ≤ 2 := by
  obtain ⟨Cb, c, Cabs, -, -, -, h⟩ := hcoarse
  obtain ⟨Cmom, C, Cσ, -, -, L₀, hL₀, hL⟩ := h Klook 1 0 hK one_pos
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (32 * (Klook + 1)))
  refine ⟨max L₀ L₂, hL₀.trans (le_max_left _ _), fun L hLL βy βx hcrit hlt h1 h2 hlook => ?_⟩
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hLL
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans hLL
  have hL1 : 1 ≤ L := hL₀.trans hL0
  obtain ⟨hhalf, h32⟩ := hL L hL0 βx hcrit h1 h2
  refine ⟨?_, by linarith⟩
  by_contra hy
  replace hy := not_le.mp hy
  have hell := hL₂ L hL2
  have hH : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [entryJ]; simp
  have hS : entryS0 L = (1 + Real.log (rangeCount L)) ^ 2 := entryS0_eq L
  set ℓ := Real.log (rangeCount L)
  have hbig : 1 ≤ entryS0 L / 32 - Klook * ℓ := by
    rw [hS]
    have h0 : 0 ≤ ℓ := by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (by linarith : 0 ≤ Klook + 1)]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hell)]
  have hcrit' : ENNReal.ofReal (1 / 2) < criticalIntensity L := by
    refine lt_of_le_of_lt ?_ hcrit
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hhalf
  have hmono := Auxiliary269.flowTime_mono_real (L := L) (a := (βy : ℝ)) (b := 1 / 2) βy.2 hy.le hcrit'
  have hlt1 := Auxiliary269.flowTime_half_lt hL1
  rw [hH] at hlook
  linarith

end Auxiliary593

theorem entry_early_pivotal_and_small_seed_estimates_of_inputs
    (h_uniform_pivotal_tail_bounds :
      (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
            ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
                ∑' v : clusterOff U ω u,
                  ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
                    (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
              ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
          (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
            ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
            ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let z := volumeBiased L β (fun A =>
              ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
                  ∂percolationMeasure L β) ≤
              ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
                (1 + z) ^ (1 / 2 : ℝ)) ∧
          (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
            ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
              let σ := closeAt U ω
              ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
                ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                  p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                  m ≤ ({e ∈ pivotalBonds σ u v |
                    p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                      p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                  ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                    ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                      ℝ≥0∞) ≤ ENNReal.ofReal R
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
              ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
                (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2))
    (h_small_seed_intensity_and_likelihood :
      ∀ (C₀ : ℝ),
      (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ,
            ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
            1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
            ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
            (βx : ℝ≥0∞) < criticalIntensity L →
            ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
            volumeBiased L βx (fun A =>
                if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
              ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
                volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
          ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ,
            ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
            1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
            ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
            ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
            ∀ next : List (Bond × Bool) → Option Bond,
            let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
              (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
            let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
              insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
            let cap := ⌊R⌋₊ + 1
            let N := rangeCount L * cap
            (∀ ω m e, next (run ω m) = some e →
              e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
                (∀ x ∈ e.1, x ∉ U) ∧
                ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
            (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
            (∀ ω, next (run ω N) = none) →
            (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
              (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
            let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
            let ratio := fun T : List (Bond × Bool) =>
              (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
            (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
              ((clusterOff U ω u).encard : ℝ≥0∞) *
                ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
              ENNReal.ofReal C * offMoment L βy U 1 u)
    (h_entry_coarse_inputs_for_early_analytic_estimates :
      ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
          ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
          ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
          ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
            EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
            EntrySigmaFourthMoment Cσ L ∧
            (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
              let H := Real.log (1 / entryJ L)
              ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
                Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
                |flowTime L β - flowTime L γ| ≤ Klook * H →
                let r := chiReal L γ / chiReal L β
                0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
                c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
                |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
                |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let j := entryJ L
            let H := Real.log (1 / j)
            let G := flowG L β
            let χ := chiReal L β
            let ξ := corrLength L β
            let ζ := zetaReal L β
            let lam := flowLambda L β
            Cb * entryR L ≤ flowTime L β - Klook * H ∧
            c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
            DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
            |gRate L β| + |vRate L β| + |uRate L β| +
              |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
            lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ order →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
              Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
              Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
              twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
              volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
                ENNReal.ofReal (Cmom k)) ∧
            j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
            (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
            ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
              let r := chiReal L γ / χ
              let scale := (1 - r) / (G * r * χ)
              0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
              |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_coarse_stopped_intensity_range :
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ ε₀ Cstar T : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 → 0 < Cstar →
            let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
            let te := flowTime L βe
            let J := fun z => ENNReal.ofReal (interaction L z)
            let K4 := fun β : ℝ≥0 =>
              let τ := twoPoint L β
              let τ2 := τ ⋆ᵣ₊ τ
              J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
            let stop₁ := fun β : ℝ≥0 =>
              |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
            let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
            let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
            let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
              stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
            te ≤ T → T ≤ entryS0 L →
            (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
              te ≤ flowTime L γ → flowTime L γ ≤ T → good γ) →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
              βe ≤ β ∧ (β : ℝ) - βe ≤ 2 * Real.exp (-te) ∧ (β : ℝ) ≤ 2 ∧
              1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2)
 (C₀ Klook : ℝ) (hKlook : 0 ≤ Klook) :
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
            (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
            p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2) ∧
    (
    (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx →
      entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
      volumeBiased L βx (fun A =>
          if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
          volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
    ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx →
      entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
      ∀ next : List (Bond × Bool) → Option Bond,
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let cap := ⌊R⌋₊ + 1
      let N := rangeCount L * cap
      (∀ ω m e, next (run ω m) = some e →
        e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
          (∀ x ∈ e.1, x ∉ U) ∧
          ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
      (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
      (∀ ω, next (run ω N) = none) →
      (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
        (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
      let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
      let ratio := fun T : List (Bond × Bool) =>
        (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ((clusterOff U ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
        ENNReal.ofReal C * offMoment L βy U 1 u)  := by
  have _hstop := h_entry_coarse_stopped_intensity_range
  have hcoarse : ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
      ∀ (Klook A : ℝ) (_order : ℕ), 0 ≤ Klook → 0 < A →
      ∃ _Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2) := by
    obtain ⟨Cb, c, Cabs, h1, h2, h3, h⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
    refine ⟨Cb, c, Cabs, h1, h2, h3, fun Klook A order hK hA => ?_⟩
    obtain ⟨Cmom, C, Cσ, hC, hCσ, L₀, hL₀, hL⟩ := h Klook A order hK hA
    refine ⟨Cmom, C, Cσ, hC, hCσ, L₀, hL₀, fun L hL' β hβ h1 h2 => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := (hL L hL').2.2.2.2.2 β hβ h1 h2
    exact ⟨h8, h9⟩
  obtain ⟨L₁, hL₁, hr⟩ := Auxiliary593.range_of_window hcoarse Klook hKlook
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL β hβ h1 h2 U u R hR
    exact (h_uniform_pivotal_tail_bounds.1) L hL β (Auxiliary593.pos_of_entry hL h1) U u R hR
  · intro j hj
    obtain ⟨C, hC⟩ := h_uniform_pivotal_tail_bounds.2.1 j hj
    refine ⟨C, fun L hL β hβ h1 h2 U u => ?_⟩
    exact hC L hL β (Auxiliary593.pos_of_entry hL h1) U u hβ
  · intro L hL β hβ h1 h2 U u m R hm hR
    exact (h_uniform_pivotal_tail_bounds.2.2) L hL β (Auxiliary593.pos_of_entry hL h1) U u m R hm hR
  · refine ⟨?_, ?_⟩
    · intro q₀ hq
      obtain ⟨C, hC⟩ := (h_small_seed_intensity_and_likelihood C₀).1 q₀ hq
      refine ⟨C, L₁, hL₁, fun L hL βy βx R hcrit hlt h1 h2 hlook hR hdiff f hf => ?_⟩
      obtain ⟨hy, hx⟩ := hr L hL βy βx hcrit hlt h1 h2 hlook
      exact hC L (hL₁.trans hL) βy βx R hy hlt hx hR hdiff hcrit f hf
    · intro r hr1
      obtain ⟨C, hC⟩ := (h_small_seed_intensity_and_likelihood C₀).2 r hr1
      refine ⟨C, L₁, hL₁, fun L hL βy βx R hcrit hlt h1 h2 hlook hR hdiff => ?_⟩
      obtain ⟨hy, hx⟩ := hr L hL βy βx hcrit hlt h1 h2 hlook
      exact hC L (hL₁.trans hL) βy βx R hy hlt hx hR hdiff

end Z6
