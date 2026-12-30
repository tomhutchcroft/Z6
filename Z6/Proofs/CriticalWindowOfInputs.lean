module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Z6.Statements.CriticalIntensity
public import Z6.Statements.Susceptibility
public import Z6.Statements.VolumeSecondMoment
public import Z6.Statements.SpatialSecondMoment
public import Z6.Statements.IsISELaw
import Z6.Statements.ISEExistsUnique

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

/-- Conditional on main:amplitudes (premise `h_amp`, the statement of `Z6.logarithmic_corrections`),
main:ise#positive-window-limit (`h_pos`, used for w > 0), main:ise#zero-window-limit (`h_zero`,
used for w = 0), main:ise#critical-tail (`h_tail`) and main:ise#conditional-limit (`h_cond`). The
law P is supplied by `Z6.ise_existsUnique`. -/
theorem critical_window_of_inputs
    (h_amp :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        9 / (2 * Real.pi ^ 3) * (cV ^ 2 / cS ^ 3) = 2 / 21 ∧
        -- χ ~ |log ε|^(2/7) / (c_G ε), with ε = β_c - β
        (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))) ∧
        -- ζ = 𝔼|K|²/χ ~ c_V / (c_G² ε²)
        (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)) ∧
        -- ξ = (χ⁻¹ 𝔼 ∑_(x∈K) |x|²)^(1/2) ~ (c_S/c_G)^(1/2) ε^(-1/2) |log ε|^(5/42)
        (fun β : ℝ≥0 =>
            Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal))
          ~[𝓝[<] βc] (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
            |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)) ∧
        -- G = ∂_β χ / χ² ~ c_G t^(-2/7), with t = log χ
        (fun β : ℝ≥0 =>
            deriv (fun b : ℝ => (susceptibility L b.toNNReal).toReal) β /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cG * Real.log (susceptibility L β).toReal ^ (-(2 / 7) : ℝ)) ∧
        -- V = ζ / χ² ~ c_V t^(-4/7)
        (fun β : ℝ≥0 =>
            (volumeSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cV * Real.log (susceptibility L β).toReal ^ (-(4 / 7) : ℝ)) ∧
        -- S = ξ² / χ ~ c_S t^(-1/21)
        (fun β : ℝ≥0 =>
            (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)))
    (h_pos :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
      ∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 < w → (∀ n, b n ≤ βc) →
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
      ∀ s > (0 : ℝ), ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun x => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        let densityTest := fun u : ℝ =>
          Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) *
            ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
        IntegrableOn densityTest (Set.Ioi s) ∧
        Tendsto (fun n : ℕ => (η n)⁻¹ *
          ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
            (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
            ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)))
    (h_zero :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
      ∀ b : ℕ → ℝ≥0, (∀ n, b n ≤ βc) →
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 0) →
      ∀ s > (0 : ℝ), ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun x => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        let densityTest := fun u : ℝ =>
          (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ *
            ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
        IntegrableOn densityTest (Set.Ioi s) ∧
        Tendsto (fun n : ℕ => (η n)⁻¹ *
          ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
            (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
            ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)))
    (h_tail :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV : ℝ, 0 < cG → 0 < cV →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      (fun n : ℕ =>
        (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
        ~[atTop] (fun n => Real.sqrt (2 / (Real.pi * cV)) *
          (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n))
    (h_cond :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        (∀ a A : ℝ, 0 < a → a ≤ A → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
          ∀ u ∈ Set.Icc a A, |r ⌊u * n⌋₊ / r n - u ^ (1 / 4 : ℝ)| < ε) ∧
        (∀ᶠ n : ℕ in atTop, 0 <
          percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}) ∧
        ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
          Tendsto (fun n : ℕ =>
            (∫ ω in {ω | (cluster ω 0).Finite ∧ n ≤ (cluster ω 0).ncard},
              (if h : (cluster ω 0).Finite then
                F (emp (cluster ω 0).ncard (r (cluster ω 0).ncard) (cluster ω 0) h) else 0)
              ∂percolationMeasure L βc) /
              (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
            atTop (𝓝 (∫ m, F m.toFiniteMeasure ∂P)))
    :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        -- the constants of Theorem `main:amplitudes`
        (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))) ∧
        (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)) ∧
        (fun β : ℝ≥0 =>
            Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal))
          ~[𝓝[<] βc] (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
            |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)) ∧
      ∃ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P ∧
        -- `r_n`, `η_n`, and `(1/c) ∑_(x ∈ S) δ_(x/a)` for a finite set `S` of sites
        let r : ℝ → ℝ := fun n =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) * (Real.log n / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun n => (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        -- the critical window
        (∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 ≤ w → (∀ n, b n ≤ βc) →
          Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
          ∀ s : ℝ, 0 < s → ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
            Tendsto (fun n : ℕ => (η n)⁻¹ *
                ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
                  (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
                  ∂percolationMeasure L (b n))
              atTop
              (𝓝 (∫ u in Set.Ioi s,
                Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) *
                  ∫ m, F (u.toNNReal •
                    (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P))) ∧
        -- the critical tail
        ((fun n : ℕ =>
            (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
          ~[atTop] (fun n => Real.sqrt (2 / (Real.pi * cV)) *
            (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n)) ∧
        -- the conditional limit at criticality
        (∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
          Tendsto (fun n : ℕ =>
              (∫ ω in {ω | (cluster ω 0).Finite ∧ n ≤ (cluster ω 0).ncard},
                  (if h : (cluster ω 0).Finite then
                    F (emp (cluster ω 0).ncard (r (cluster ω 0).ncard) (cluster ω 0) h)
                  else 0)
                  ∂percolationMeasure L βc) /
                (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
            atTop (𝓝 (∫ m, F m.toFiniteMeasure ∂P))) := by
  obtain ⟨L₁, hL₁⟩ := h_amp
  obtain ⟨L₂, hL₂⟩ := h_pos
  obtain ⟨L₃, hL₃⟩ := h_zero
  obtain ⟨L₄, hL₄⟩ := h_tail
  obtain ⟨L₅, hL₅⟩ := h_cond
  obtain ⟨P, hP, -⟩ := ise_existsUnique
  refine ⟨max L₁ (max L₂ (max L₃ (max L₄ L₅))), fun L hL => ?_⟩
  have h1 : L₁ ≤ L := by omega
  have h2 : L₂ ≤ L := by omega
  have h3 : L₃ ≤ L := by omega
  have h4 : L₄ ≤ L := by omega
  have h5 : L₅ ≤ L := by omega
  obtain ⟨βc, hβc, hβc0, cG, cV, cS, hcG, hcV, hcS, -, hχ, hζ, hξ, -, -, -⟩ := hL₁ L h1
  refine ⟨βc, hβc, hβc0, cG, cV, cS, hcG, hcV, hcS, hχ, hζ, hξ, P, hP, ?_⟩
  intro r η emp
  obtain ⟨-, -, hcond⟩ := hL₅ L h5 βc hβc hβc0 cG cV cS hcG hcV hcS hχ hζ hξ P hP
  refine ⟨?_, hL₄ L h4 βc hβc hβc0 cG cV hcG hcV hχ hζ, hcond⟩
  intro b w hw hb hlim s hs F
  rcases hw.lt_or_eq with hw | rfl
  · obtain ⟨-, hpos⟩ := hL₂ L h2 βc hβc hβc0 cG cV cS hcG hcV hcS hχ hζ hξ P hP b w hw hb hlim s hs F
    exact hpos
  · obtain ⟨-, hzero⟩ := hL₃ L h3 βc hβc hβc0 cG cV cS hcG hcV hcS hχ hζ hξ P hP b hb hlim s hs F
    convert hzero using 4 with u
    simp [div_eq_inv_mul]

end Z6

end
