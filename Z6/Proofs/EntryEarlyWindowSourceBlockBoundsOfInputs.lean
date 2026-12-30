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
import Z6.Proofs.ChiBijection
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryEarlyWindowSourceBlockBoundsOfInputsAux

/-!
# Early-window source block bounds

The chart, the variation identity and `1 ≤ E ≤ 2` come from the early positive variation input; the
clipped bounds and the error from the early clipped source bounds input; the bounded energy from the
coarse inputs (`EntryBoundedEnergy`); the mark-moment comparison `z ζ(B z) ≤ 24 y ζ(B y)` on `z/2 ≤
y ≤ z` from `V → 1` in entry:coarse, since `ζ = V χ²`; no scale window and no `EntryHistory`
hypothesis is needed. Lookback times lie in `[C_b R, s₀]` for `L` large.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

/-- The lookback history starts after `C_b R` once `log D_L ≥ 32 (Klook + W + C_b + 2)`. -/
private theorem time_arith {K W Cb X t : ℝ} (hK : 0 ≤ K) (hW : 0 ≤ W) (hCb : 0 ≤ Cb)
    (hX : 32 * (K + W + Cb + 2) ≤ X) (hlo : (1 + X) ^ 2 / 32 - K * X ≤ t) :
    Cb * (1 + X) ≤ t - W * X := by
  have hX0 : 0 ≤ X := by linarith
  have hp : (1 + X) * (32 * (K + W + Cb + 2)) ≤ (1 + X) * X :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  nlinarith

/-- The mark-moment comparison on a dyadic block from `ζ = V χ²` and `1/2 ≤ V ≤ 3/2`. -/
private theorem zeta_block {y z Vy Vz ζy ζz : ℝ} (hy : 0 < y) (hzy : z ≤ 2 * y) (hyz : y ≤ z)
    (hζy : ζy = Vy * y ^ 2) (hζz : ζz = Vz * z ^ 2) (hVy : 1 / 2 ≤ Vy) (hVz : Vz ≤ 3 / 2) :
    z * ζz ≤ 24 * (y * ζy) := by
  have hz : 0 < z := hy.trans_le hyz
  have hz3 : z ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ hz.le hzy 3
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  rw [hζy, hζz]
  calc
    z * (Vz * z ^ 2) ≤ z * (3 / 2 * z ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVz hz2) hz.le
    _ = 3 / 2 * z ^ 3 := by ring
    _ ≤ 3 / 2 * (2 * y) ^ 3 := by linarith
    _ = 24 * (y * (1 / 2 * y ^ 2)) := by ring
    _ ≤ 24 * (y * (Vy * y ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hVy hy2
      have := mul_le_mul_of_nonneg_left this hy.le
      linarith

set_option linter.unusedVariables false in
/-- E ≤ 2 (from the early positive variation input) and b ≤ σ = d_y τ give 0 ≤ P ≤ 2(τ_z - τ_l); the
good block is dominated by k_z = ∫ 2 Csrc H⁴ q_y dy; its mass and L² norm come from bounded energy
(EntryBoundedEnergy, coarse interval) and the scale comparison entry:history-comparison. The clipped
clauses are those of the early clipped source bounds, in the same form as on the stopped interval.
entry:analytic#early-row-height and entry:analytic#early-row-rates -/
theorem entry_early_window_source_block_bounds_of_inputs
    (h_entry_early_window_clipped_source_bounds : ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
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
          σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v))
    (h_entry_early_window_positive_variation : ∀ (W Klook : ℝ) (hW : 0 < W) (hKlook : 0 ≤ Klook),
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
        ((∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)))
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
    (h_entry_coarse_early_regime_v2 :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
    (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
        (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))))
    (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
    (hKlook : 0 ≤ Klook) :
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
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (Csrc * H ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)) := by
  classical
  -- Clipped source input: clipped bounds and error (major with constant `Cs`).
  obtain ⟨Cs, hCs, N₁, -, hsrc⟩ :=
    h_entry_early_window_clipped_source_bounds W P Klook hW hP hKlook
  -- Positive variation input: chart, variation identity and `1 ≤ E ≤ 2`.
  obtain ⟨N₂, -, hvar⟩ := h_entry_early_window_positive_variation W Klook hW hKlook
  -- Coarse inputs: bounded energy on `[C_b R, s₀]`.
  obtain ⟨Cb, _, Cabs, hCb, _, hCabs, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨_, _, _, _, _, N₃, _, hcoarse⟩ := hco 0 1 0 le_rfl one_pos
  -- entry:coarse: `V → 1` on `[C_b' R, s₀]`.
  obtain ⟨Cb', _, _, hCb', _, _, _, _, _, hV, _⟩ := h_entry_coarse_early_regime_v2
  obtain ⟨N₄, -, hVε⟩ := hV (1 / 2) (by norm_num)
  let Cm := max Cb Cb'
  have hCm : 0 ≤ Cm := hCb.le.trans (le_max_left _ _)
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp
    (tendsto_atTop.mp tendsto_log_rangeCount (32 * (Klook + W + Cm + 2)))
  let C := 48 * Cs * (1 + Real.sqrt Cabs)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, N₁ + N₂ + N₃ + N₄ + N₅ + 1, by omega, ?_⟩
  intro L hL β hβ hlo hhi x v₀ x₀
  have hL1 : 1 ≤ L := by omega
  obtain ⟨B, hxB, hcB, hiB, hvB⟩ := hvar L (by omega) β hβ hlo hhi
  obtain ⟨B', -, -, hiB', hsrc'⟩ := hsrc L (by omega) β hβ hlo hhi
  obtain ⟨err₀, herr₀, -, hsrc₀⟩ := hsrc'
  obtain ⟨hvariation, hE⟩ := hvB
  obtain ⟨-, henergy, -⟩ := hcoarse L (by omega)
  have hVL := hVε L (by omega)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx : 0 < x := chiReal_pos hβ'
  have hd : 0 < entryJ L := entryJ_pos hL1
  have hd1 : entryJ L ≤ 1 := by
    unfold entryJ
    exact inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL1)
  have hv : 0 < v₀ := Real.rpow_pos_of_pos hd W
  have hv1 : v₀ ≤ 1 := Real.rpow_le_one hd.le hd1 hW.le
  have hx₀ : 0 < x₀ := mul_pos hv hx
  have hxx : x₀ ≤ x := mul_le_of_le_one_left hx.le hv1
  have hHX : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [entryJ, one_div, inv_inv]
  have hX := hN₅ L (by omega)
  have hlogx₀ : Real.log x₀ = Real.log x - W * Real.log (1 / entryJ L) := by
    show Real.log (entryJ L ^ W * chiReal L β) = Real.log (chiReal L β) - W * Real.log (1 / entryJ L)
    rw [Real.log_mul hv.ne' hx.ne', Real.log_rpow hd, one_div, Real.log_inv]
    ring
  have hfx : flowTime L β = Real.log x := rfl
  have hR : 1 ≤ entryR L := one_le_entryR hL1
  have hlowx₀ : Cm * entryR L ≤ Real.log x₀ := by
    have hlo' := hlo
    rw [hlogx₀, ← hfx]
    rw [hHX, entryS0_eq] at hlo'
    rw [hHX, entryR_eq]
    exact time_arith hKlook hW.le hCm hX hlo'
  have hx₀1 : 1 < x₀ := by
    by_contra h
    have h1 := Real.log_nonpos hx₀.le (not_lt.mp h)
    have h2 : 0 < Cm * entryR L :=
      mul_pos (hCb.trans_le (le_max_left _ _)) (zero_lt_one.trans_le hR)
    linarith
  have hsub (y : ℝ) (hy : y ∈ Icc x₀ x) : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hiB y hy).1).trans_lt hβ
  have hχinv (y : ℝ) (hy : y ∈ Icc x₀ x) : chiReal L (B y) = y := (hiB y hy).2
  have htime (y : ℝ) (hy : y ∈ Icc x₀ x) :
      Cm * entryR L ≤ flowTime L (B y) ∧ flowTime L (B y) ≤ entryS0 L := by
    have hfy : flowTime L (B y) = Real.log y := by
      unfold flowTime
      rw [hχinv y hy]
    have h1 := Real.log_le_log hx₀ hy.1
    have h2 := Real.log_le_log (hx₀.trans_le hy.1) hy.2
    rw [hfy]
    exact ⟨hlowx₀.trans h1, h2.trans (hfx ▸ hhi)⟩
  have hpos (y : ℝ) (hy : y ∈ Icc x₀ x) : 0 < (B y : ℝ) := by
    by_contra h
    have h0 : (B y : ℝ) = 0 := le_antisymm (not_lt.mp h) (B y).2
    have h1 := hχinv y hy
    rw [h0, Auxiliary815.chiReal_zero'] at h1
    linarith [hy.1]
  have heq (y : ℝ) (hy : y ∈ Icc x₀ x) : B' y = B y := by
    have hsub' := (ENNReal.coe_le_coe.mpr (hiB' y hy).1).trans_lt hβ
    exact NNReal.coe_injective ((Auxiliary745.chi_strictMonoOn hL1).1.injOn
      (Auxiliary745.coe_mem hL1 hsub') (Auxiliary745.coe_mem hL1 (hsub y hy))
      ((hiB' y hy).2.trans (hiB y hy).2.symm))
  have hBmono : MonotoneOn B (Icc x₀ x) := by
    intro y hy z hz h
    apply NNReal.coe_le_coe.mp
    exact (Auxiliary745.chi_strictMonoOn hL1).1.le_iff_le (Auxiliary745.coe_mem hL1 (hsub y hy))
      (Auxiliary745.coe_mem hL1 (hsub z hz)) |>.mp (by simpa only [hχinv y hy, hχinv z hz] using h)
  have hVbd (y : ℝ) (hy : y ∈ Icc x₀ x) :
      1 / 2 ≤ flowV L (B y) ∧ flowV L (B y) ≤ 3 / 2 ∧
        zetaReal L (B y) = flowV L (B y) * y ^ 2 := by
    obtain ⟨t1, t2⟩ := htime y hy
    have hε := hVL (B y) (hsub y hy)
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hR)).trans t1) t2
    have hVa : |flowV L (B y) - 1| ≤ 1 / 2 := by
      linarith [abs_nonneg (flowG L (B y) - 1), abs_nonneg (flowS L (B y) / entryQJ L - 1)]
    obtain ⟨hl, hu⟩ := abs_le.mp hVa
    have hy0 : y ≠ 0 := (hx₀.trans_le hy.1).ne'
    refine ⟨by linarith, by linarith, ?_⟩
    rw [flowV, hχinv y hy]
    field_simp
  have hzeta : ∀ y ∈ Icc x₀ x, ∀ z ∈ Icc x₀ x, z / 2 ≤ y → y ≤ z →
      z * zetaReal L (B z) ≤ 24 * (y * zetaReal L (B y)) := by
    intro y hy z hz hzy hyz
    obtain ⟨hVy, -, hζy⟩ := hVbd y hy
    obtain ⟨-, hVz, hζz⟩ := hVbd z hz
    exact zeta_block (hx₀.trans_le hy.1) (by linarith) hyz hζy hζz hVy hVz
  have henergy' (z : ℝ) (hz : z ∈ Icc x₀ x) : markedSquareIntegral L (B z) ≤ Cabs := by
    obtain ⟨t1, t2⟩ := htime z hz
    exact (henergy (B z) (hsub z hz)
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hR)).trans t1) t2).2
  refine ⟨B, hxB, hcB, hiB, ?_⟩
  intro τ σ H a b E
  apply Auxiliary2547.assemble_blocks_const hL1 hx₀ hxx hcB hsub hpos hχinv hBmono hCs hC hCabs
    (P := P) (H := H) (err₀ := err₀) (fun U u v y => a U u v y / y) b E
  · exact fun U u v => ⟨(hvariation U u v).1, (hvariation U u v).2.1⟩
  · intro U u v y
    dsimp only [b]
    ring
  · exact hE
  · exact hzeta
  · exact henergy'
  · intro U u y hy
    simpa only [heq y hy] using herr₀ U u y hy
  · intro U u v y hy
    have hs := hsrc₀ U u v y hy
    dsimp only at hs
    simpa only [heq y hy] using hs
  · rfl

end Z6
