module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.EntryEarlyWindowMixedReturnEntryAndExceptionalRowsOfInputsAux2
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.CriticalDistanceIntegralInLogTime

/-!
# Early-window entry and exceptional rows of the mixed return

The inputs are used as follows.
* `entry_early_window_clipped_source_bounds` (W = 48, the given `P`, `Klook`): the chart `B` and
the sign `0 ≤ b ≤ σ`, from which variation of constants gives the decomposition of `τ_β`.
* `entry_early_window_late_fourier_bounds` (at `Klook + 48`): the bound on `∫ φ⁴` at the time and
the smoothed weak `L^(3/2)` norm at the time and at every history scale in `[j⁴⁸ χ, χ]`.
* `entry_early_window_rooted_test_tree_norm` (`m = 10⁵`, `q₀ = 4`, `Klook`): the tree norm.
* `entry_coarse_inputs_for_early_analytic_estimates` (at `Klook + 48`, `A = 1`): the comparison
  `ξ_y²/ξ_x² = (y/x)(1 + O(jH))` on the window and `0 < ξ²`. The crude critical `L^(3/2)` norm of
  `μ` used for the `λ` rows is replaced by the `L^(4/3)` norm of `J * μ` from the weak norm. The
  incoming mixture and the interpolated tree norm are not needed.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem entry_early_window_mixed_return_entry_and_exceptional_rows_of_inputs
    (h_entry_early_window_incoming_mixture : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P) (hKlook : 0 ≤ Klook),
    ∃ Csrc : ℝ, 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (Csrc * entryJ L ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (Csrc * H ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_entry_early_window_clipped_source_bounds : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P) (hKlook : 0 ≤ Klook),
    ∃ Csrc : ℝ, 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v))
    (h_entry_early_window_rooted_test_tree_norm : ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (h_entry_early_window_rooted_test_interpolated_tree_norm : ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) * scaledNorm L β r (fun x => (g x).toReal))
    (h_entry_early_window_late_fourier_bounds : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / entryJ L)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / entryJ L)) ^ 4))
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
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ (P cSrc Cerr : ℝ), P₀ ≤ P → 0 < cSrc → 0 < Cerr →
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
        let χ := chiReal L β
        let d := entryJ L
        let k : ℝ := 48
        let m : ℕ := 100000
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H := Real.log (1 / d)
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ cSrc * H ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
            ENNReal.ofReal (Cerr * d ^ P)) →
          let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
            if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
            else ∫⁻ s in Set.Icc x₀ χ,
              let g := cSrc * H ^ 4 * markedKernel L (atχ s) (y-x)
              let e := err s A x y
              ENNReal.ofReal (factor s A x y * source s A x y *
                (if i = 1 then g else e) / ((g+e) * χ))
          let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
            sourceRowRate L β (arm i)
              (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
          (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
            (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤ ENNReal.ofReal (C * d ^ 3)
 := by
  obtain ⟨Cb, c, Cabs, hCb, hc, hCabs, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  have hK' : (0 : ℝ) ≤ Klook + 48 := by linarith
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, L₁, hL₁1, hL₁⟩ := hco (Klook + 48) 1 1 hK' one_pos
  obtain ⟨CW, hCW, hLF⟩ := h_entry_early_window_late_fourier_bounds (Klook + 48) hK'
  obtain ⟨C4, hC4, L₂, hL₂1, hLF4⟩ := hLF 4 (by norm_num)
  obtain ⟨CT, hCT, L₃, hL₃1, htr⟩ :=
    h_entry_early_window_rooted_test_tree_norm 100000 (by norm_num) 4 (by norm_num) le_rfl
      Klook hKlook
  refine ⟨100, by norm_num, fun P cSrc Cerr hP hcSrc hCerr => ?_⟩
  obtain ⟨Csrc, hCsrc, L₄, hL₄1, hsb⟩ :=
    h_entry_early_window_clipped_source_bounds 48 P Klook (by norm_num) (by linarith) hKlook
  obtain ⟨L₅, hL₅⟩ := eventually_atTop.mp
    (Auxiliary603.tendsto_entryR.eventually_ge_atTop (max 71 (32 * (Klook + 49 + Cb))))
  refine ⟨CT * (2 * C4) ^ (1 / 2 : ℝ) *
      (3 * 2 ^ (7 / 4 : ℝ) * ((4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 +
        2 * (2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) +
        3 * ((2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ))), by positivity,
    max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (⌈8 * Cc ^ 2⌉₊ + 1))))), le_max_of_le_left hL₁1, ?_⟩
  intro L hL β hβ hs1 hs2
  simp only [max_le_iff] at hL
  obtain ⟨hLL₁, hLL₂, hLL₃, hLL₄, hLL₅, hLL₆⟩ := hL
  have hL1 : 1 ≤ L := hL₁1.trans hLL₁
  -- the logarithmic scale
  obtain ⟨H, hH_def⟩ : ∃ H : ℝ, Real.log (1 / entryJ L) = H := ⟨_, rfl⟩
  have hd0 : 0 < entryJ L := entryJ_pos hL1
  have hrL : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
  have hd1 : entryJ L ≤ 1 := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    show ((rangeCount L : ℕ) : ℝ)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith)
  have hRH : entryR L = 1 + H := by
    rw [entryR, ← hH_def, one_div]
  have hS0 : entryS0 L = (1 + H) ^ 2 := by rw [entryS0, hRH]
  have hRX : max 71 (32 * (Klook + 49 + Cb)) ≤ 1 + H := hRH ▸ hL₅ L hLL₅
  have hH70 : 70 ≤ H := by
    have := le_max_left (71 : ℝ) (32 * (Klook + 49 + Cb)); linarith
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨hwin, hwin49⟩ := Auxiliary2618.window_arith hKlook hCb.le hH0
    ((le_max_right _ _).trans hRX)
  rw [← hS0, ← hRH] at hwin
  rw [← hS0] at hwin49
  rw [hH_def] at hs1
  -- smallness of `C j H`
  have hdsmall : Cc * entryJ L * H ≤ 1 / 2 := by
    have h1 := Auxiliary2525.mul_log_inv_le_sqrt hd0
    rw [hH_def] at h1
    have hL6 : (8 * Cc ^ 2 : ℝ) + 1 ≤ L := by
      have := Nat.le_ceil (8 * Cc ^ 2)
      have h2 : ((⌈8 * Cc ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hLL₆
      push_cast at h2
      linarith
    have hdle : entryJ L ≤ 1 / (16 * Cc ^ 2) := by
      show ((rangeCount L : ℕ) : ℝ)⁻¹ ≤ 1 / (16 * Cc ^ 2)
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have hsq : Real.sqrt (entryJ L) ≤ 1 / (4 * Cc) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc entryJ L ≤ 1 / (16 * Cc ^ 2) := hdle
        _ = (1 / (4 * Cc)) ^ 2 := by field_simp; ring
    calc Cc * entryJ L * H = Cc * (entryJ L * H) := by ring
      _ ≤ Cc * (2 * Real.sqrt (entryJ L)) := mul_le_mul_of_nonneg_left h1 hCc.le
      _ ≤ Cc * (2 * (1 / (4 * Cc))) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  -- the time and the chart
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hftβ : flowTime L β = Real.log (chiReal L β) := rfl
  have hlog48 : Real.log (entryJ L ^ (48 : ℝ) * chiReal L β) = flowTime L β - 48 * H := by
    rw [Real.log_mul (by positivity) hχ.ne', Real.log_rpow hd0, ← hH_def, one_div, Real.log_inv,
      hftβ]
    ring
  have hx₀ : 1 < entryJ L ^ (48 : ℝ) * chiReal L β := by
    have h2 : 0 < Real.log (entryJ L ^ (48 : ℝ) * chiReal L β) := by
      rw [hlog48]; linarith
    have := Real.exp_lt_exp.mpr h2
    rwa [Real.exp_zero, Real.exp_log (by positivity)] at this
  obtain ⟨B, hBx, hBc, hBi, err', -, -, hsrc⟩ := hsb L hLL₄ β hβ (by rw [hH_def]; exact hs1) hs2
  have hB0 : ∀ y ∈ Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β), 0 < B y := by
    intro y hy
    by_contra hn
    have h0 : B y = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
    have h1 : flowTime L (B y : ℝ) = Real.log y := by
      unfold flowTime; rw [(hBi y hy).2]
    rw [h0, NNReal.coe_zero, Auxiliary745.flowTime_zero] at h1
    have hy1 : 1 < y := hx₀.trans_le hy.1
    have := Real.log_pos hy1
    linarith
  -- window facts for intensities below `β` on the history scales
  have hwinb : ∀ b : ℝ≥0, b ≤ β → entryJ L ^ (48 : ℝ) * chiReal L β ≤ chiReal L b →
      chiReal L b ≤ chiReal L β →
      (b : ℝ≥0∞) < criticalIntensity L ∧
      entryS0 L / 32 - (Klook + 48) * H ≤ flowTime L b ∧
      flowTime L b ≤ entryS0 L ∧ flowTime L β - flowTime L b ≤ 48 * H ∧
      0 ≤ flowTime L β - flowTime L b := by
    intro b hb h1 h2
    have hbc : (b : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast hb) hβ
    have hpos : 0 < entryJ L ^ (48 : ℝ) * chiReal L β := by positivity
    have hftb : flowTime L b = Real.log (chiReal L b) := rfl
    have hl1 : Real.log (entryJ L ^ (48 : ℝ) * chiReal L β) ≤ flowTime L b := by
      rw [hftb]; exact Real.log_le_log hpos h1
    have hl2 : flowTime L b ≤ flowTime L β := by
      rw [hftb, hftβ]; exact Real.log_le_log (hpos.trans_le h1) h2
    rw [hlog48] at hl1
    refine ⟨hbc, ?_, hl2.trans hs2, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  have hft0 : Cb * entryR L ≤ flowTime L β := by linarith
  have hcoβ := (hL₁ L hLL₁).2.2.2.2.1 β hβ hft0 hs2
  rw [hH_def] at hcoβ
  have hxiβ : 0 < xiSqReal L β := by
    obtain ⟨-, -, -, h, -⟩ := hcoβ β hβ hft0 hs2
      (by rw [sub_self, abs_zero]; exact mul_nonneg hK' hH0)
    exact h
  have hξ : 0 < corrLength L β := Real.sqrt_pos.mpr hxiβ
  have hxi : ∀ b : ℝ≥0, b ≤ β → entryJ L ^ (48 : ℝ) * chiReal L β ≤ chiReal L b →
      chiReal L b ≤ chiReal L β →
      xiSqReal L β * (chiReal L b / chiReal L β) / 2 ≤ xiSqReal L b := by
    intro b hb h1 h2
    obtain ⟨hbc, hw1, hw2, hw3, hw4⟩ := hwinb b hb h1 h2
    have hab : |flowTime L β - flowTime L b| ≤ (Klook + 48) * H := by
      rw [abs_of_nonneg hw4]
      exact hw3.trans (mul_le_mul_of_nonneg_right (by linarith) hH0)
    obtain ⟨-, -, hχb, -, -, -, hrat, -⟩ := hcoβ b hbc (by linarith) hw2 hab
    have hr0 : 0 < chiReal L b / chiReal L β := div_pos hχb hχ
    have hlow : 1 / 2 ≤ (xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β) := by
      have := neg_abs_le ((xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β) - 1)
      linarith
    rw [le_div_iff₀ hr0, le_div_iff₀ hxiβ] at hlow
    linarith
  have hweak : ∀ b : ℝ≥0, b ≤ β → entryJ L ^ (48 : ℝ) * chiReal L β ≤ chiReal L b →
      chiReal L b ≤ chiReal L β →
      (latticeWeakNorm L b (3 / 2)
        (fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y))) ^ 3 ≤
        ENNReal.ofReal (CW * (1 + (Real.log (1 / entryJ L)) ^ 4)) := by
    intro b hb h1 h2
    obtain ⟨hbc, hw1, hw2, -, -⟩ := hwinb b hb h1 h2
    exact (hLF4 L hLL₂ b hbc (by rw [hH_def]; exact hw1) hw2).1
  have hβwin : entryS0 L / 32 - (Klook + 48) * Real.log (1 / entryJ L) ≤ flowTime L β := by
    rw [hH_def]; linarith
  obtain ⟨-, hLFi, hLFb⟩ := hLF4 L hLL₂ β hβ hβwin hs2
  exact Auxiliary2618.early_rows hL1 hβ (by linarith : (100 : ℝ) ≤ P) hcSrc hCerr hCT hC4 hCW hd1
    (by rw [hH_def]; exact hH70) le_rfl hξ hxi hweak
    (fun g hg => htr L hLL₃ β hβ (by rw [hH_def]; exact hs1) hs2 g hg) hLFi hLFb B hBx hBc
    (fun y hy => ⟨(hBi y hy).1, (hBi y hy).2, hB0 y hy⟩)
    (fun A x y s hs => (hsrc A x y s hs).1.trans (hsrc A x y s hs).2.1)

end Z6
