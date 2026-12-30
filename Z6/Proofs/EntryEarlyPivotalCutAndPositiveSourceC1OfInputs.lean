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
import all Z6.Proofs.DeletedTwoPointPositiveSourceDecompositionAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedReturnInterpolatedBaselinesSuppliersAux2

/-!
# Early positive source decomposition from the four early-window inputs

The variation, block and mixture witnesses are taken at zero lookback and agree on the window
because the susceptibility is injective below the critical intensity. The common exceptional
kernel is the incoming error plus a rescaled copy of the block error, taken at a stronger
exponent. The change of scale of the block error uses the correlation-length comparison of the
coarse inputs at lookback W.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2549

private noncomputable abbrev pt (L : ℕ) (B : ℝ → ℝ≥0) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ) (y : ℝ) :=
  (twoPointOff L (B y) U u v).toReal

private noncomputable abbrev coeff (L : ℕ) (B : ℝ → ℝ≥0) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ) (y : ℝ) :=
  if pt L B U u v y = 0 then 0 else
    min ((Real.log (1 / entryJ L) ^ 2)⁻¹) (y * sigmaOff L (B y) U u v / pt L B U u v y)

private noncomputable abbrev src (L : ℕ) (B : ℝ → ℝ≥0) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ) (y : ℝ) :=
  sigmaOff L (B y) U u v - coeff L B U u v y * pt L B U u v y / y

private noncomputable abbrev prop (L : ℕ) (x : ℝ) (B : ℝ → ℝ≥0) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ) (y : ℝ) :=
  Real.exp (∫ z in y..x, coeff L B U u v z / z)

private noncomputable abbrev maj (L : ℕ) (B : ℝ → ℝ≥0) (C : ℝ) (u v : Fin 6 → ℤ) (y : ℝ) :=
  C * Real.log (1 / entryJ L) ^ 4 * markedKernel L (B y) (v - u)

private noncomputable abbrev full (L : ℕ) (x : ℝ) (B : ℝ → ℝ≥0) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ) (y : ℝ) := prop L x B U u v y * src L B U u v y

private noncomputable abbrev part (L : ℕ) (x : ℝ) (B : ℝ → ℝ≥0) (A : ℝ)
    (g : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ) (y : ℝ) :=
  prop L x B U u v y * (src L B U u v y *
    (maj L B A u v y / (maj L B A u v y + g U u y v)))

variable {L : ℕ} {a x : ℝ} {B D : ℝ → ℝ≥0}

private theorem prop_eq (he : EqOn D B (Icc a x)) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    EqOn (prop L x D U u v) (prop L x B U u v) (Icc a x) := by
  intro y hy
  unfold prop
  apply congrArg Real.exp
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hy.2]
  intro z hz
  simp only [coeff, pt, he (show z ∈ Icc a x from ⟨hy.1.trans hz.1, hz.2⟩)]

private theorem full_eq (he : EqOn D B (Icc a x)) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    EqOn (full L x D U u v) (full L x B U u v) (Icc a x) := by
  intro y hy
  rw [full, full, prop_eq he U u v hy]
  simp only [src, coeff, pt, he hy]

private theorem part_eq (he : EqOn D B (Icc a x)) (A : ℝ)
    (g : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ) :
    EqOn (part L x D A g U u v) (part L x B A g U u v) (Icc a x) := by
  intro y hy
  rw [part, part, prop_eq he U u v hy]
  simp only [src, coeff, pt, maj, he hy]

private theorem variation (hax : a ≤ x) (he : EqOn D B (Icc a x)) (U : Finset (Fin 6 → ℤ))
    (u v : Fin 6 → ℤ)
    (h : IntervalIntegrable (fun y => coeff L D U u v y / y) volume a x ∧
      IntervalIntegrable (full L x D U u v) volume a x ∧
      pt L D U u v x = prop L x D U u v a * pt L D U u v a + ∫ y in a..x, full L x D U u v y) :
    IntervalIntegrable (fun y => coeff L B U u v y / y) volume a x ∧
      IntervalIntegrable (full L x B U u v) volume a x ∧
      pt L B U u v x = prop L x B U u v a * pt L B U u v a + ∫ y in a..x, full L x B U u v y := by
  have hF : EqOn (full L x D U u v) (full L x B U u v) (uIcc a x) := by
    rw [uIcc_of_le hax]
    exact full_eq he U u v
  refine ⟨IntervalIntegrable.congr ?_ h.1, IntervalIntegrable.congr
    (hF.mono uIoc_subset_uIcc) h.2.1, ?_⟩
  · rw [uIoc_of_le hax]
    intro y hy
    simp only [coeff, pt, he (Ioc_subset_Icc_self hy)]
  · have hh := h.2.2
    rw [intervalIntegral.integral_congr hF, prop_eq he U u v (left_mem_Icc.mpr hax)] at hh
    simpa only [pt, he (left_mem_Icc.mpr hax), he (right_mem_Icc.mpr hax)] using hh

private theorem continuous_exp_primitive (hax : a ≤ x) {f : ℝ → ℝ}
    (h : IntervalIntegrable f volume a x) :
    ContinuousOn (fun y => Real.exp (∫ z in y..x, f z)) (Icc a x) := by
  rw [← uIcc_of_le hax]
  exact (intervalIntegral.continuousOn_primitive_interval_left
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr h.def')).rexp

private theorem marked_nonneg (L : ℕ) (b : ℝ≥0) (z : Fin 6 → ℤ) : 0 ≤ markedKernel L b z :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem maj_mono {C I : ℝ} (h : I ≤ C) (u v : Fin 6 → ℤ) (y : ℝ) :
    maj L B I u v y ≤ maj L B C u v y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (marked_nonneg L _ _)

/-- The rescaled majorant over the merged error gives a smaller proportional split. -/
private theorem good_le {E b h k i g A C : ℝ} (hE : 0 < E) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hg : 0 ≤ g) (hA : 0 < A) (hC : 0 < C) :
    0 ≤ E * (b * (C * h * k / (C * h * k + (i + C / A * g)))) ∧
      E * (b * (C * h * k / (C * h * k + (i + C / A * g)))) ≤
        E * (b * (A * h * k / (A * h * k + g))) := by
  have hgc : 0 ≤ C / A * g := by positivity
  refine ⟨by positivity, ?_⟩
  apply mul_le_mul_of_nonneg_left _ hE.le
  apply mul_le_mul_of_nonneg_left _ hb
  rcases (mul_nonneg hh hk).eq_or_lt with h0 | hpos
  · have h1 : C * h * k = 0 := by rw [mul_assoc, ← h0, mul_zero]
    have h2 : A * h * k = 0 := by rw [mul_assoc, ← h0, mul_zero]
    rw [h1, h2, zero_div, zero_div]
  · have hn : 0 < C * h * k := by rw [mul_assoc]; exact mul_pos hC hpos
    have hm : 0 < A * h * k := by rw [mul_assoc]; exact mul_pos hA hpos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : A * h * k * (C / A * g) = C * h * k * g := by field_simp
    nlinarith [mul_nonneg hm.le hi]

/-- The correlation-length comparison on the window from the coarse relative bound. -/
private theorem xi_cmp {W j r X Y e : ℝ} (hW : 0 < W) (hj : 0 < j) (hj1 : j ≤ 1)
    (hr : j ^ W ≤ r) (hX : 0 < X) (hY : 0 ≤ Y) (he : |Y / X / r - 1| ≤ e) (he2 : e ≤ 1 / 2) :
    j ^ W * Real.sqrt X ≤ 2 * Real.sqrt Y := by
  have hv : 0 < j ^ W := Real.rpow_pos_of_pos hj W
  have hv1 : j ^ W ≤ 1 := Real.rpow_le_one hj.le hj1 hW.le
  have hr0 : 0 < r := hv.trans_le hr
  have h1 : 1 / 2 ≤ Y / X / r := by linarith [(abs_le.mp he).1]
  rw [div_div, le_div_iff₀ (mul_pos hX hr0)] at h1
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hY]
  have h2 : (j ^ W) ^ 2 ≤ j ^ W := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hX.le, mul_le_mul_of_nonneg_right hr hX.le]

end Auxiliary2549

open Auxiliary2549

set_option linter.unusedVariables false in
/-- Uses: the variation premise gives the variation identity and the bounds on E; the block premise
(at the exponent P + 1 + 3W) gives the dyadic blocks and the block error; the mixture premise
gives the chart B, the incoming error, the clipped bounds, the normalized exceptional kernel and
the mixture; the coarse premise (at lookback W) gives positivity of the susceptibility and of the
correlation length and the correlation-length comparison on the window. -/
theorem entry_early_pivotal_cut_and_positive_source_c1_of_inputs
    (h_entry_early_window_positive_variation :
    ∀ (W Klook : ℝ) (hW : 0 < W) (hKlook : 0 ≤ Klook),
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
    (h_entry_early_window_source_block_bounds :
    ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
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
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (h_entry_early_window_incoming_mixture :
    ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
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
    (W P : ℝ) (hW : 0 < W) (hP : 0 < P) :
    ∃ c C₁ C₂ cut Ccut Csrc : ℝ,
    0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cut ∧ 0 < Ccut ∧ 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) :=
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      F20b.EarlyPositiveSource W P Csrc L β := by
  obtain ⟨Lv, -, hv⟩ := h_entry_early_window_positive_variation W 0 hW le_rfl
  obtain ⟨A, hA, Ld, -, hd⟩ := h_entry_early_window_source_block_bounds W (P + 1 + W * 3) 0 hW
    (by positivity) le_rfl
  obtain ⟨I, hI, Li, -, hi⟩ := h_entry_early_window_incoming_mixture W P 0 hW hP le_rfl
  obtain ⟨Cb, c, Cabs, -, -, -, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cw, Cσ, -, -, Lc, -, hco'⟩ := hco W 1 0 hW.le one_pos
  obtain ⟨Ns, hs⟩ := Auxiliary351.small Cw one_pos
  obtain ⟨Np, hp⟩ := Auxiliary269.exists_entryJ_small one_pos
    (show (0 : ℝ) < 1 / (32 * 2 ^ (P + 1 + W * 3)) by positivity)
  let C := max A (2 * I)
  have haC : A ≤ C := le_max_left _ _
  have hiC : 2 * I ≤ C := le_max_right _ _
  have hIC : I ≤ C := le_trans (by linarith only [hI] : I ≤ 2 * I) hiC
  have hC0 : 0 < C := hA.trans_le haC
  have hCA : 0 < C / A := div_pos hC0 hA
  refine ⟨1, 1, 1, 1, 1, C, one_pos, one_pos, one_pos, one_pos, one_pos, hC0,
    max (max (max Lv Ld) (max Li Lc)) (max (max Ns Np) 1), (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro L hL β hβ hlo hhi j H a' pv
  have hL1 : 1 ≤ L := by omega
  have hj : 0 < entryJ L := entryJ_pos hL1
  obtain ⟨hj4, hjs⟩ := hs L (by omega) hL1 (entryJ L) hj (by rw [inv_one, one_mul])
  have hjp : 32 * 2 ^ (P + 1 + W * 3) * entryJ L ≤ 1 := by
    have h := hp L (by omega) hL1
    rw [inv_one, one_mul, le_div_iff₀ (by positivity)] at h
    linarith
  have hH : 0 ≤ Real.log (1 / entryJ L) :=
    Real.log_nonneg ((one_le_div hj).mpr (by linarith))
  have hlo' : entryS0 L / 32 - 0 * Real.log (1 / entryJ L) ≤ flowTime L β := by
    rw [zero_mul, sub_zero]
    exact hlo
  obtain ⟨-, -, -, -, hcomp, hbig⟩ := hco' L (by omega)
  obtain ⟨hR, -⟩ := hbig β hβ hlo hhi
  have hRβ : Cb * entryR L ≤ flowTime L β := by linarith [mul_nonneg hW.le hH]
  obtain ⟨-, hx, -, hξβ, -⟩ := hcomp β hβ hRβ hhi β hβ hRβ hhi
    (by rw [sub_self, abs_zero]; exact mul_nonneg hW.le hH)
  show F20b.EarlyPositiveSource W P C L β
  unfold F20b.EarlyPositiveSource
  intro x v₀ x₀
  have hx₀ : 0 < x₀ := mul_pos (Real.rpow_pos_of_pos hj _) hx
  have hxx : x₀ ≤ x := mul_le_of_le_one_left hx.le
    (Real.rpow_le_one hj.le (by linarith) hW.le)
  obtain ⟨B, hBx, hBc, hB, i, hir, hime, hib, hit, μ, hμ, hmass, hmix⟩ :=
    hi L (by omega) β hβ hlo' hhi
  obtain ⟨V, -, -, hV, hvf, hve⟩ := hv L (by omega) β hβ hlo' hhi
  obtain ⟨D, -, -, hD, g, hgr, hgm, -, hblocks⟩ := hd L (by omega) β hβ hlo' hhi
  have hev : EqOn V B (Icc x₀ x) := fun y hy =>
    Auxiliary351.inverse_eq hL1 hβ (hV y hy).1 (hB y hy).1 ((hV y hy).2.trans (hB y hy).2.symm)
  have hed : EqOn D B (Icc x₀ x) := fun y hy =>
    Auxiliary351.inverse_eq hL1 hβ (hD y hy).1 (hB y hy).1 ((hD y hy).2.trans (hB y hy).2.symm)
  -- the correlation length at the window times
  have hξ (y : ℝ) (hy : y ∈ Icc x₀ x) :
      entryJ L ^ W * corrLength L β ≤ 2 * corrLength L (B y) := by
    obtain ⟨hyβ, hyc⟩ := hB y hy
    have hy0 : 0 < y := hx₀.trans_le hy.1
    have hγ : ((B y : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr hyβ).trans_lt hβ
    have hft : flowTime L (B y) = Real.log y := by
      show Real.log (chiReal L (B y)) = _
      rw [hyc]
    have hfβ : flowTime L β = Real.log x := rfl
    have hlog : Real.log x - W * Real.log (1 / entryJ L) ≤ Real.log y := by
      have h := Real.log_le_log hx₀ hy.1
      rw [show x₀ = entryJ L ^ W * x from rfl, Real.log_mul (by positivity) hx.ne',
        Real.log_rpow hj] at h
      rw [one_div, Real.log_inv]
      linarith
    have hyx : Real.log y ≤ Real.log x := Real.log_le_log hy0 hy.2
    rw [hfβ] at hR hhi
    have hRy : Cb * entryR L ≤ flowTime L (B y) := by rw [hft]; linarith
    have hsy : flowTime L (B y) ≤ entryS0 L := by rw [hft]; linarith
    have habs : |flowTime L β - flowTime L (B y)| ≤ W * Real.log (1 / entryJ L) := by
      rw [hft, hfβ, abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨-, -, -, hX, -, -, hcmp, -⟩ := hcomp β hβ hRβ (hfβ ▸ hhi) (B y) hγ hRy hsy habs
    rw [hyc] at hcmp
    exact xi_cmp hW hj (by linarith) ((le_div_iff₀ hx).mpr hy.1) hX
      (xiSqReal_nonneg L (B y)) hcmp hjs
  have hvar (U u v) := variation (L := L) hxx hev U u v (hvf U u v)
  have he (U u v y) (hy : y ∈ Icc x₀ x) :
      1 ≤ prop L x B U u v y ∧ prop L x B U u v y ≤ 2 :=
    (prop_eq (L := L) hev U u v hy) ▸ hve U u v y hy
  have hEc (U u v) : ContinuousOn (prop L x B U u v) (Icc x₀ x) :=
    continuous_exp_primitive hxx (hvar U u v).1
  have hgB (U u y) (hy : y ∈ Icc x₀ x) :
      (∀ v, 0 ≤ g U u y v) ∧ scaledNorm L (B y) 2 (g U u y) ≤
        ENNReal.ofReal (A * entryJ L ^ (P + 1 + W * 3)) := by
    rw [← hed hy]
    exact hgr U u y hy
  have hnorm (U u y) (hy : y ∈ Icc x₀ x) :=
    Auxiliary351.extra_norm (L := L) (β := β) (γ := B y) hC0 hA hP hW hj hj4 hjp hj (by linarith)
      (hξ y hy) (f := fun v => C / A * g U u y v) (g := g U u y)
      (E := fun v => prop L x B U u v y)
      (fun v => ⟨mul_nonneg hCA.le ((hgB U u y hy).1 v), le_rfl⟩)
      (fun v => ⟨by linarith [(he U u v y hy).1], (he U u v y hy).2⟩) (hgB U u y hy).2
  have hξβ' : 0 < corrLength L β := Real.sqrt_pos.mpr hξβ
  have hfi (U u v) : IntervalIntegrable (fun y => prop L x B U u v y * (C / A * g U u y v))
      volume x₀ x :=
    Auxiliary351.bounded_integrable hxx hξβ'
      (by positivity : 0 ≤ C / 2 * entryJ L ^ (P - W / 2))
      (f := fun y v => prop L x B U u v y * (C / A * g U u y v))
      (fun y hy => (hnorm U u y hy).2) v
      ((((hEc U u v).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).mul
        (aemeasurable_const.mul ((hgm U u v).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))))
  let err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ :=
    fun U u y v => i U u y v + C / A * g U u y v
  have hie (U u y) (hy : y ∈ Icc x₀ x) (v) : i U u y v ≤ err U u y v :=
    le_add_of_nonneg_right (mul_nonneg hCA.le ((hgB U u y hy).1 v))
  have hei (U u v) : IntervalIntegrable (fun y => prop L x B U u v y * err U u y v)
      volume x₀ x := by
    refine IntervalIntegrable.congr (fun y _ => ?_) (((hit U u).1 v).add (hfi U u v))
    simp only [err, mul_add]
    rfl
  refine ⟨B, hBx, hBc, hB, err, ?_, ?_, ?_, ⟨hvar, he⟩, ?_, ?_, μ, hμ, ?_, ?_⟩
  · intro U u y hy
    exact ⟨fun v => add_nonneg ((hir U u y hy).1 v) (mul_nonneg hCA.le ((hgB U u y hy).1 v)),
      Auxiliary351.scaled_add hI hiC (Real.rpow_pos_of_pos hj P).le (hir U u y hy).2
        (hnorm U u y hy).1⟩
  · intro U u v
    exact (hime U u v).add (aemeasurable_const.mul (hgm U u v))
  · intro U u v y hy
    obtain ⟨hb, hbs, hb', hs'⟩ := hib U u v y hy
    have hm := maj_mono (L := L) (B := B) hIC u v y
    have hi'' := hie U u y hy v
    exact ⟨hb, hbs, hb'.trans (add_le_add hm hi''),
      hs'.trans (add_le_add (add_le_add le_rfl hm) hi'')⟩
  · intro z hz
    obtain ⟨k, hk, hkn, hk'⟩ := hblocks z hz
    refine ⟨k, hk, ?_, ?_⟩
    · rw [hed hz] at hkn
      exact hkn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haC (by positivity)) (hx₀.le.trans hz.1)))
    · intro l hl U u v
      have hl' : x₀ ≤ l := (le_max_left _ _).trans hl.1
      have hlx : l ∈ Icc x₀ x := ⟨hl', hl.2.trans hz.2⟩
      have sub : uIcc l z ⊆ Icc x₀ x := by
        rw [uIcc_of_le hl.2]
        exact Icc_subset_Icc hl' hz.2
      have sub' : uIcc l z ⊆ uIcc x₀ x := by rwa [uIcc_of_le hxx]
      have subI : Icc l z ⊆ Icc x₀ x := Icc_subset_Icc hl' hz.2
      have hb := hk' l hl U u v
      have hF := (full_eq (L := L) hed U u v).mono sub
      have hG := (part_eq (L := L) hed A g U u v).mono sub
      have hblock := intervalIntegral.integral_congr (μ := volume) hF
      have hpart := intervalIntegral.integral_congr (μ := volume) hG
      have hGi : IntervalIntegrable (part L x B A g U u v) volume l z :=
        IntervalIntegrable.congr (hG.mono uIoc_subset_uIcc) hb.2.1
      have hmeas : AEMeasurable (maj L B C u v) (volume.restrict (Ioc l z)) :=
        ((measurable_const (a := C * Real.log (1 / entryJ L) ^ 4)).mul
          (Auxiliary2478.meas_marked L (v - u))).comp_aemeasurable
          ((hBc.mono (Ioc_subset_Icc_self.trans subI)).aemeasurable measurableSet_Ioc)
      have hn (y) (hy : y ∈ Icc l z) := good_le (E := prop L x B U u v y)
        (b := src L B U u v y) (h := Real.log (1 / entryJ L) ^ 4)
        (k := markedKernel L (B y) (v - u)) (i := i U u y v) (g := g U u y v)
        (by linarith [(he U u v y (subI hy)).1]) (hib U u v y (subI hy)).1 (by positivity)
        (marked_nonneg L _ _) ((hir U u y (subI hy)).1 v) ((hgB U u y (subI hy)).1 v) hA hC0
      have hcommon : IntervalIntegrable (fun y => prop L x B U u v y * (src L B U u v y *
          (maj L B C u v y / (maj L B C u v y + err U u y v)))) volume l z :=
        Auxiliary351.good_int hl.2 ((hEc U u v).mono subI) hmeas
          (fun y hy => ⟨by linarith [(he U u v y (subI hy)).1], hn y hy⟩)
          ((hvar U u v).2.1.mono_set sub') ((hei U u v).mono_set sub') hGi
      have hmono := intervalIntegral.integral_mono_on hl.2 hcommon hGi
        (fun y hy => (hn y hy).2)
      have hτz : pt L D U u v z = pt L B U u v z := by rw [pt, pt, hed hz]
      have hτl : pt L D U u v l = pt L B U u v l := by rw [pt, pt, hed hlx]
      have htau : 2 * (pt L D U u v z - pt L D U u v l) =
          2 * (pt L B U u v z - pt L B U u v l) := by rw [hτz, hτl]
      exact ⟨(hvar U u v).2.1.mono_set sub', hcommon,
        hb.2.2.1.trans_eq hblock, hblock.ge.trans (hb.2.2.2.1.trans_eq htau),
        htau.ge.trans (hb.2.2.2.2.1.trans_eq (congrArg (2 * ·) hτz)),
        hmono.trans (hpart.ge.trans hb.2.2.2.2.2)⟩
  · intro U u
    refine ⟨hei U u, ?_⟩
    have htot := Auxiliary351.scaled_integral hx₀.le hx hxx
      (f := fun y v => prop L x B U u v y * (C / A * g U u y v)) (hfi U u)
      (fun y hy => (hnorm U u y hy).2)
    refine le_trans (le_of_eq ?_)
      (Auxiliary351.scaled_add hI hiC (Real.rpow_pos_of_pos hj _).le (hit U u).2 htot)
    congr 1
    funext v
    rw [← mul_add, ← intervalIntegral.integral_add ((hit U u).1 v) (hfi U u v)]
    refine congrArg (fun t => x⁻¹ * t) (intervalIntegral.integral_congr fun y _ => ?_)
    exact mul_add _ _ _
  · exact hmass.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hIC (pow_nonneg hH _)))
  · intro z
    refine ⟨(hmix z).1, (hmix z).2.trans (add_le_add le_rfl ?_)⟩
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hxx ((hit ∅ 0).1 z)
      (hei ∅ 0 z) (fun y hy => mul_le_mul_of_nonneg_left (hie ∅ 0 y hy z)
        (by linarith [(he ∅ 0 z y hy).1]))) (inv_nonneg.mpr hx.le)

end Z6
