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
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.CriticalDistanceIntegralInLogTime

/-!
# Early-window incoming positive mixture

The logarithm `H = log(1/j)` is constant, so the propagated good majorant is `A H⁴ q` with `A` the
constant of the clipped source bounds (applied at the power `P + 3W`); the scale comparison `j^W
ξ(β) ≤ 2 ξ(B y)` on the history `[j^W χ, χ]` comes from the coarse-inputs intensity comparison
(lookback `W`, times in `[C_b R, s₀]` for large `L`) in place of the stopped scale window; the
measurability clause of the error follows from the interval integrability of `E · err` and `E > 0`
continuous.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

/-- The lookback history starts after `C_b R` once `log D_L ≥ 32 (Klook + W + C_b + 2)`. -/
theorem Auxiliary2548.time_arith {K W Cb X t : ℝ} (hK : 0 ≤ K) (hW : 0 ≤ W) (hCb : 0 ≤ Cb)
    (hX : 32 * (K + W + Cb + 2) ≤ X) (hlo : (1 + X) ^ 2 / 32 - K * X ≤ t) :
    Cb * (1 + X) ≤ t - W * X := by
  have hX0 : 0 ≤ X := by linarith
  have hp : (1 + X) * (32 * (K + W + Cb + 2)) ≤ (1 + X) * X :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  nlinarith

set_option linter.unusedVariables false in
theorem entry_early_window_incoming_mixture_of_inputs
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
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (Csrc * entryJ L ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (Csrc * H ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z := by
  let Q := P + W * 3
  have hQ : 0 < Q := by positivity
  obtain ⟨A, hA, N₁, -, hsrc⟩ :=
    h_entry_early_window_clipped_source_bounds W Q Klook hW hQ hKlook
  obtain ⟨N₂, -, hvar⟩ := h_entry_early_window_positive_variation W Klook hW hKlook
  obtain ⟨Cb, c₀, Cabs, hCb, -, -, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cx, Cσ, -, -, N₃, -, hcoarse⟩ := hco W 1 0 hW.le one_pos
  obtain ⟨N₄, hsmall⟩ := Auxiliary350.small Cx one_pos
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp
    (tendsto_atTop.mp tendsto_log_rangeCount (32 * (Klook + W + Cb + 2)))
  let Cs := max A (max (16 * A * 2 ^ Q) (2 * A * W))
  have hCA : A ≤ Cs := le_max_left _ _
  have hCQ : 16 * A * 2 ^ Q ≤ Cs := (le_max_left _ _).trans (le_max_right _ _)
  have hCW : 2 * A * W ≤ Cs := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cs, hA.trans_le hCA, N₁ + N₂ + N₃ + N₄ + N₅ + 1, by omega, ?_⟩
  intro L hL β hβ hlo hhi x v x₀
  have hL1 : 1 ≤ L := by omega
  obtain ⟨B, hxB, hcB, hiB, hvB⟩ := hvar L (by omega) β hβ hlo hhi
  obtain ⟨B', -, -, hiB', hsrc'⟩ := hsrc L (by omega) β hβ hlo hhi
  obtain ⟨e, he1, -, he2⟩ := hsrc'
  obtain ⟨hvariation, hE⟩ := hvB
  obtain ⟨-, -, -, -, hcmp, -⟩ := hcoarse L (by omega)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx : 0 < x := chiReal_pos hβ'
  have hd : 0 < entryJ L := entryJ_pos hL1
  obtain ⟨hd4, -, heps⟩ := hsmall L (by omega) hL1 (entryJ L) hd (by rw [inv_one, one_mul])
  have hd1 : entryJ L ≤ 1 := by linarith only [hd4]
  have hv : 0 < v := Real.rpow_pos_of_pos hd W
  have hv1 : v ≤ 1 := Real.rpow_le_one hd.le hd1 hW.le
  have hx₀ : 0 < x₀ := mul_pos hv hx
  have hxx : x₀ ≤ x := mul_le_of_le_one_left hx.le hv1
  have hHX : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [entryJ, one_div, inv_inv]
  have hX := hN₅ L (by omega)
  have ht0 : 0 ≤ Real.log (1 / entryJ L) := by
    rw [hHX]
    linarith
  have hlogx₀ : Real.log x₀ = Real.log x - W * Real.log (1 / entryJ L) := by
    show Real.log (entryJ L ^ W * chiReal L β) = Real.log (chiReal L β) - W * Real.log (1 / entryJ L)
    rw [Real.log_mul hv.ne' hx.ne', Real.log_rpow hd, one_div, Real.log_inv]
    ring
  have hfx : flowTime L β = Real.log x := rfl
  have hlowx₀ : Cb * entryR L ≤ Real.log x₀ := by
    rw [hlogx₀, ← hfx]
    rw [hHX, entryS0_eq] at hlo
    rw [hHX, entryR_eq]
    exact Auxiliary2548.time_arith hKlook hW.le hCb.le hX hlo
  have hsub (y) (hy : y ∈ Set.Icc x₀ x) : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hiB y hy).1).trans_lt hβ
  have htime (y) (hy : y ∈ Set.Icc x₀ x) : Cb * entryR L ≤ flowTime L (B y) ∧
      flowTime L (B y) ≤ entryS0 L ∧
      |flowTime L β - flowTime L (B y)| ≤ W * Real.log (1 / entryJ L) := by
    have hfy : flowTime L (B y) = Real.log y := by
      unfold flowTime
      rw [(hiB y hy).2]
    have h1 := Real.log_le_log hx₀ hy.1
    have h2 := Real.log_le_log (hx₀.trans_le hy.1) hy.2
    rw [hfy, hfx]
    refine ⟨hlowx₀.trans h1, h2.trans (hfx ▸ hhi), ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hβlow : Cb * entryR L ≤ flowTime L β :=
    hfx ▸ hlowx₀.trans (Real.log_le_log hx₀ hxx)
  have hxi (y) (hy : y ∈ Set.Icc x₀ x) : v * corrLength L β ≤ 2 * corrLength L (B y) := by
    obtain ⟨t1, t2, t3⟩ := htime y hy
    have hc := hcmp β hβ hβlow hhi (B y) (hsub y hy) t1 t2 (by simpa only [one_mul] using t3)
    dsimp only at hc
    obtain ⟨-, -, -, hξβ, -, -, hr, -⟩ := hc
    have hr' : chiReal L (B y) / chiReal L β = y / x := by rw [(hiB y hy).2]
    rw [hr'] at hr
    have hyx : 0 < y / x := div_pos (hx₀.trans_le hy.1) hx
    have hvr : v ≤ y / x := (le_div_iff₀ hx).mpr hy.1
    have hhalf : 1 / 2 ≤ (xiSqReal L (B y) / xiSqReal L β) / (y / x) := by
      linarith [(abs_le.mp hr).1]
    rw [le_div_iff₀ hyx, le_div_iff₀ hξβ] at hhalf
    have h1 : v * xiSqReal L β ≤ 2 * xiSqReal L (B y) := by
      linarith [mul_le_mul_of_nonneg_right hvr hξβ.le]
    have hb : 0 ≤ corrLength L β := Real.sqrt_nonneg _
    have hg : 0 ≤ corrLength L (B y) := Real.sqrt_nonneg _
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, corrLength_sq, corrLength_sq]
    have hv2 : v ^ 2 ≤ v := pow_le_of_le_one hv.le hv1 two_ne_zero
    have hγ0 : 0 ≤ xiSqReal L (B y) := by rw [← corrLength_sq]; positivity
    linarith [mul_le_mul_of_nonneg_right hv2 hξβ.le]
  have heq (y) (hy : y ∈ Set.Icc x₀ x) : B' y = B y := by
    have hsub' := (ENNReal.coe_le_coe.mpr (hiB' y hy).1).trans_lt hβ
    exact NNReal.coe_injective ((Auxiliary745.chi_strictMonoOn hL1).1.injOn
      (Auxiliary745.coe_mem hL1 hsub') (Auxiliary745.coe_mem hL1 (hsub y hy))
      ((hiB' y hy).2.trans (hiB y hy).2.symm))
  have hlogv : Real.log (1 / v) = W * Real.log (1 / entryJ L) := by
    show Real.log (1 / entryJ L ^ W) = W * Real.log (1 / entryJ L)
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_rpow hd]
    ring
  refine ⟨B, hxB, hcB, hiB, ?_⟩
  intro τ σ H a b E
  let D := A * H ^ 4
  have hD : 0 ≤ D := by positivity
  have hDC : D ≤ Cs * H ^ 4 := mul_le_mul_of_nonneg_right hCA (by positivity)
  let q := fun (z : Fin 6 → ℤ) y => markedKernel L (B y) z
  have hq (z y) : 0 ≤ q z y := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hiq (z) : IntervalIntegrable (q z) volume x₀ x :=
    Auxiliary350.marked_integrable hβ hxx hcB (fun y hy => (hiB y hy).1) z
  let err := fun (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) y (z : Fin 6 → ℤ) =>
    max (b U u z y - D * q (z - u) y) 0
  have herr (U u y) (hy : y ∈ Set.Icc x₀ x) :
      scaledNorm L (B y) 2 (err U u y) ≤ ENNReal.ofReal (A * entryJ L ^ Q) := by
    obtain ⟨hn, hnorm⟩ := he1 U u y hy
    rw [heq y hy] at hnorm
    refine (Auxiliary350.scaled_mono (fun z => le_max_right _ _) ?_).trans hnorm
    intro z
    have hb := (he2 U u z y hy).2.2.1
    simp only [heq y hy] at hb
    have hb' : b U u z y ≤ D * q (z - u) y + e U u y z := hb
    exact max_le (sub_le_iff_le_add'.mpr hb') (hn z)
  have hi (U u z) : IntervalIntegrable (fun y => E U u z y * err U u y z) volume x₀ x :=
    Auxiliary350.excess_integrable (b := b U u z) (hvariation U u z).1 (hvariation U u z).2.1
      (hiq (z - u))
  have hEc (U u z) : ContinuousOn (fun y => (E U u z y)⁻¹) (Icc x₀ x) := by
    have hint : IntegrableOn (fun t => a U u z t / t) (uIcc x₀ x) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (hvariation U u z).1.def'
    have h := (intervalIntegral.continuousOn_primitive_interval_left hint).rexp
    rw [uIcc_of_le hxx] at h
    exact h.inv₀ fun y _ => (Real.exp_pos _).ne'
  have hmeas (U u z) : AEMeasurable (fun y => err U u y z) (volume.restrict (Icc x₀ x)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxx).mp
      (hi U u z)).aestronglyMeasurable.aemeasurable
    have h2 := ((hEc U u z).mono Ioc_subset_Icc_self).aemeasurable (μ := volume) measurableSet_Ioc
    refine (h2.mul h1).congr (Eventually.of_forall fun y => ?_)
    have hE0 : E U u z y ≠ 0 := (Real.exp_pos _).ne'
    simp only [Pi.mul_apply]
    rw [← mul_assoc, inv_mul_cancel₀ hE0, one_mul]
  refine ⟨err, ?_⟩
  intro major
  refine ⟨?_, hmeas, ?_, ?_⟩
  · intro U u y hy
    refine ⟨fun z => le_max_right _ _, (herr U u y hy).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul hCA (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hW]))
      (Real.rpow_nonneg hd.le _) (hA.le.trans hCA)
  · intro U u z y hy
    have hb := he2 U u z y hy
    simp only [heq y hy] at hb
    exact ⟨hb.1, hb.2.1, Auxiliary350.clipped (t := τ U u z y) ENNReal.toReal_nonneg
      (hx₀.trans_le hy.1) rfl hDC (hq _ _)⟩
  intro errTot
  constructor
  · intro U u
    refine ⟨hi U u, Auxiliary350.scaled_integral (f := fun y z => E U u z y * err U u y z)
      hx₀.le hx hxx (hi U u) ?_⟩
    intro y hy
    exact Auxiliary350.transfer hd hd1 hd (by linarith only [hd]) (hxi y hy) hA hP hW hCQ
      (fun z => mul_nonneg (zero_le_one.trans (hE U u z y hy).1) (le_max_right _ _))
      (fun z => mul_le_mul_of_nonneg_right (hE U u z y hy).2 (le_max_right _ _)) (herr U u y hy)
  obtain ⟨μ, hμ, hmμ, hqμ⟩ := Auxiliary350.mixture hx hv hv1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD)
  refine ⟨μ, hμ, hmμ.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · rw [hlogv]
    calc
      _ = 2 * A * W * H ^ 5 := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCW (pow_nonneg ht0 _)
  · intro z
    obtain ⟨hz, hmix⟩ := hqμ (q z) (hiq z)
    refine ⟨hz, ?_⟩
    rw [show (∫ t, t * markedKernel L (B (t * x)) z ∂μ) = _ from hmix]
    apply Auxiliary350.normalize (E := E ∅ 0 z) (b := b ∅ 0 z) (e := fun y => err ∅ 0 y z)
      hx hv hv1 hD hxB (hiB x₀ (Set.left_mem_Icc.mpr hxx)).2 rfl
      (hvariation ∅ 0 z).2.2 (hvariation ∅ 0 z).2.1 (hE ∅ 0 z) (hiq z) (hq z) (hi ∅ 0 z)
    intro y
    simp only [err, sub_zero]

end Z6
