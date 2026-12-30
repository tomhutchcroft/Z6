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
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.DeletedTwoPointPositiveVariationAux
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Proofs.MixedReturnInterpolatedBaselinesSuppliersAux2
import Z6.Assembly.DeletedTwoPointIntensityDerivative

/-!
# Early-window mixed return: the arm cover from the incoming mixture

The early incoming mixture (entry:analytic#early-incoming-mixture) supplies the chart `B`, the
error kernel and the pointwise source bounds `0 ≤ b ≤ σ`, `b ≤ C H⁴ q + e` for every deleted set.
Here `H = log (1/j)` is constant and the cut of the two source types is `j^(-1/8)`, as in the
early row inputs.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2620

/-- The early-window arm cover: on a chart `B` of the susceptibility with the source bounds of the
early incoming mixture, the deleted two-point function `τ^A_β(a, x)/χ` is at most the sum of the
entry arm, the good arm and the exceptional arm. The error kernel is indexed as in
`entry_early_window_incoming_mixture`. -/
theorem arm_cover {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hle : x₀ ≤ chiReal L β)
    (B : ℝ → ℝ≥0) (hBχ : B (chiReal L β) = β) (hBc : ContinuousOn B (Icc x₀ (chiReal L β)))
    (hBi : ∀ y ∈ Icc x₀ (chiReal L β), B y ≤ β ∧ chiReal L (B y) = y)
    (hB0 : ∀ y ∈ Icc x₀ (chiReal L β), 0 < B y)
    (Hc cSrc : ℝ)
    (err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ) :
    let χ := chiReal L β
    let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      (twoPointOff L (B s) A x y).toReal
    let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      if τ s A x y = 0 then 0 else min ((Hc ^ 2)⁻¹)
        (s * sigmaOff L (B s) A x y / τ s A x y)
    let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      sigmaOff L (B s) A x y - coeff s A x y * τ s A x y / s
    let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      Real.exp (∫ r in s..χ, coeff r A x y / r)
    (∀ (U : Finset (Fin 6 → ℤ)) u v,
      AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ χ))) →
    (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Icc x₀ χ →
      0 ≤ source y U u v ∧ source y U u v ≤ sigmaOff L (B y) U u v ∧
      source y U u v ≤ cSrc * Hc ^ 4 * markedKernel L (B y) (v - u) + err U u y v) →
    let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
      if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
      else ∫⁻ s in Icc x₀ χ,
        let g := cSrc * Hc ^ 4 * markedKernel L (B s) (y-x)
        let e := err A x s y
        ENNReal.ofReal (factor s A x y * source s A x y *
          (if i = 1 then g else e) / ((g+e) * χ))
    ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ∑ i : Fin 3, arm i A a x := by
  intro χ τ coeff source factor herrm hsrc arm A a x
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hsub (y) (hy : y ∈ Icc x₀ χ) : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hBi y hy).1).trans_lt hβ
  have hder := fun (γ : ℝ≥0) (h0 : 0 < γ) (hl : (γ : ℝ≥0∞) < criticalIntensity L)
      (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) =>
    (deleted_two_point_intensity_derivative hL h0 hl U u v).1
  -- variation of constants on the chart
  have key := Auxiliary2433.duhamel (k := (Hc ^ 2)⁻¹) hx₀ hle
    (g := fun y => (twoPointOff L (B y) A a x).toReal)
    (s := fun y => sigmaOff L (B y) A a x)
    (h := fun _ => Hc)
    (Auxiliary2433.comp_continuousOn hder hBc hB0 hsub A a x)
    (fun y hy => Auxiliary2433.comp_hasDerivAt hL hder (Icc_mem_nhds hy.1 hy.2) hBc
      (fun z hz => (hBi z hz).2) (hB0 y (Ioo_subset_Icc_self hy))
      (hsub y (Ioo_subset_Icc_self hy)) A a x)
    (fun y hy => (hsrc A a x y hy).1.trans (hsrc A a x y hy).2.1)
    (fun y _ => ENNReal.toReal_nonneg)
    aemeasurable_const (fun _ _ => le_rfl)
  obtain ⟨-, hint, hd, -⟩ := key
  have hBm : AEMeasurable B (volume.restrict (Icc x₀ χ)) :=
    hBc.aemeasurable measurableSet_Icc
  have hgm : AEMeasurable (fun s => cSrc * Hc ^ 4 * markedKernel L (B s) (x - a))
      (volume.restrict (Icc x₀ χ)) := by
    exact ((Auxiliary2478.meas_marked L (x - a)).comp_aemeasurable hBm).const_mul _
  have hEb : AEMeasurable (fun s => factor s A a x * source s A a x)
      (volume.restrict (Icc x₀ χ)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint).aemeasurable
  have hmeas : AEMeasurable (fun s => ENNReal.ofReal (factor s A a x * source s A a x *
      err A a s x / ((cSrc * Hc ^ 4 * markedKernel L (B s) (x - a) + err A a s x) * χ)))
      (volume.restrict (Icc x₀ χ)) :=
    (((hEb.mul (herrm A a x)).div ((hgm.add (herrm A a x)).mul_const χ))).ennreal_ofReal
  have hcov := Auxiliary2110.duhamel_le_arms (g := fun s => cSrc * Hc ^ 4 * markedKernel L (B s) (x - a))
    (e := fun s => err A a s x) hχ hle hint hd
    (fun s _ => (Real.exp_pos _).le)
    (fun s hs => (hsrc A a x s hs).2.2) hmeas
  have hconv : twoPointOff L β A a x / susceptibility L β =
      ENNReal.ofReal (τ χ A a x / χ) := by
    have h1 : twoPointOff L β A a x ≤ 1 := prob_le_one
    have h2 : twoPointOff L β A a x ≤ 1 * susceptibility L β := by
      rw [one_mul]
      exact h1.trans (one_le_susceptibility L β)
    have hne : twoPointOff L β A a x / susceptibility L β ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.div_le_of_le_mul h2)
    simp only [τ, χ, hBχ]
    rw [chiReal_coe, ← ENNReal.toReal_div, ENNReal.ofReal_toReal hne]
  rw [hconv, Fin.sum_univ_three, add_assoc]
  refine hcov.trans (le_of_eq ?_)
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [arm, h1, h2, h21, ↓reduceIte]
  rfl

set_option linter.unusedVariables false in
/-- The exploration norm of `J * μ` on the early window is at most the sum of the nine arm-pair rows
of the early chart. The chart `B` and the error kernel are those of the early incoming mixture
(entry:analytic#early-incoming-mixture, at `Klook = 0`); the coarse inputs (at `Klook = 0`, `A = W
+ 1`) give `χ ≥ j^(-(W+1))`, hence `x₀ > 1` and `B > 0` on the chart. -/
theorem exploration_le_arms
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
    (h_entry_early_window_incoming_mixture : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
    (hKlook : 0 ≤ Klook),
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
    (W P : ℝ) (hW : 0 < W) (hP : 0 < P) :
    ∃ Csrc : ℝ, 0 < Csrc ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let d := entryJ L
      let x₀ := d ^ W * χ
      let H := Real.log (1 / d)
      ∃ B : ℝ → ℝ≥0, B χ = β ∧ ContinuousOn B (Icc x₀ χ) ∧
        (∀ y ∈ Icc x₀ χ, B y ≤ β ∧ chiReal L (B y) = y ∧ 0 < B y) ∧
      ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Icc x₀ χ →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (Csrc * d ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ χ))) ∧
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (B s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
            (s * sigmaOff L (B s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (B s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
          if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
          else ∫⁻ s in Icc x₀ χ,
            let g := Csrc * H ^ 4 * markedKernel L (B s) (y-x)
            let e := err A x s y
            ENNReal.ofReal (factor s A x y * source s A x y *
              (if i = 1 then g else e) / ((g+e) * χ))
        let g (x : Fin 6 → ℤ) :=
          ∑' z, ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z))
        let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
          sourceRowRate L β (arm i) (fun x => ∑' z, ENNReal.ofReal (interaction L z) *
            arm j ∅ 0 (x - z)) p.1 p.2
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Icc x₀ χ →
          0 ≤ source y U u v ∧ source y U u v ≤ Csrc * H ^ 4 * markedKernel L (B y) (v - u) +
            err U u y v) ∧
        ∀ m : ℝ, 1 ≤ m →
          (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m) ≤
            ∑ i : Fin 3, ∑ j : Fin 3, (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1 / m) := by
  obtain ⟨Cb, c, Cabs, hCb, hc, hCabs, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, L₂, hL₂1, hL₂⟩ := hco 0 (W + 1) 1 le_rfl (by positivity)
  obtain ⟨Csrc, hCsrc, L₁, hL₁1, hinc⟩ := h_entry_early_window_incoming_mixture W P 0 hW hP le_rfl
  refine ⟨Csrc, hCsrc, max L₁ L₂, le_max_of_le_left hL₁1, ?_⟩
  intro L hL β hβ hs1 hs2 χ d x₀ H
  have hLa : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLb : L₂ ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := hL₁1.trans hLa
  obtain ⟨-, -, -, -, -, hlast⟩ := hL₂ L hLb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hχA, -⟩ := hlast β hβ hs1 hs2
  have hs1' : entryS0 L / 32 - 0 * Real.log (1 / entryJ L) ≤ flowTime L β := by
    rw [zero_mul, sub_zero]; exact hs1
  obtain ⟨B, hBx, hBc, hBi, err, herr, herrm, hsrc, -, -⟩ := hinc L hLa β hβ hs1' hs2
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hd0 : 0 < d := entryJ_pos hL1
  have hd2 : d ≤ 1 / 2 := by
    have hr : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
    have h2 : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    show ((rangeCount L : ℕ) : ℝ)⁻¹ ≤ 1 / 2
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hx₀1 : 1 < x₀ := by
    have h1 : d ^ W * d ^ (-(W + 1)) = d⁻¹ := by
      rw [← Real.rpow_add hd0, show W + -(W + 1) = -1 by ring, Real.rpow_neg_one]
    have h2 : 1 < d⁻¹ := by
      rw [lt_inv_comm₀ one_pos hd0, inv_one]; linarith
    calc (1 : ℝ) < d ^ W * d ^ (-(W + 1)) := h1 ▸ h2
      _ ≤ d ^ W * χ := mul_le_mul_of_nonneg_left hχA (Real.rpow_nonneg hd0.le _)
  have hx₀ : 0 < x₀ := one_pos.trans hx₀1
  have hle : x₀ ≤ χ := mul_le_of_le_one_left hχ.le (Real.rpow_le_one hd0.le (by linarith) hW.le)
  have hB0 : ∀ y ∈ Icc x₀ χ, 0 < B y := by
    intro y hy
    by_contra hn
    have h0 : B y = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
    have h1 : flowTime L (B y : ℝ) = Real.log y := by
      unfold flowTime; rw [(hBi y hy).2]
    rw [h0, NNReal.coe_zero, Auxiliary745.flowTime_zero] at h1
    have hy1 : 1 < y := hx₀1.trans_le hy.1
    have := Real.log_pos hy1
    linarith
  refine ⟨B, hBx, hBc, fun y hy => ⟨(hBi y hy).1, (hBi y hy).2, hB0 y hy⟩, err, herr, herrm, ?_⟩
  intro τ coeff source factor arm g tested
  refine ⟨fun U u v y hy => ⟨(hsrc U u v y hy).1, (hsrc U u v y hy).2.2.1⟩, fun m hm => ?_⟩
  have hcov := arm_cover hL1 hβ hx₀ hle B hBx hBc hBi hB0 H Csrc err herrm
    (fun U u v y hy => ⟨(hsrc U u v y hy).1, (hsrc U u v y hy).2.1, (hsrc U u v y hy).2.2.1⟩)
  exact Auxiliary2110.explorationNorm_le_armNorms hm Finset.univ arm hcov

end Auxiliary2620

end Z6

end
