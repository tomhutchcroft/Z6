module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
import Z6.Proofs.DeletedTwoPointPositiveSourceDecompositionAux

/-!
# Positive source decomposition on the stopped interval

The inverse susceptibility agrees on the whole history for the independent variation, block and
mixture witnesses. The common exceptional kernel adds a measurable part of the block error to the
incoming error.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary351

open Set

private noncomputable abbrev pt (L : ℕ) (B : ℝ → ℝ≥0) (U : Finset Site) (u v : Site) (y : ℝ) :=
  (twoPointOff L (B y) U u v).toReal

private noncomputable abbrev logScale (L : ℕ) (B : ℝ → ℝ≥0) (y : ℝ) :=
  Real.log (1 / flowLambda L (B y))

private noncomputable abbrev coeff (L : ℕ) (B : ℝ → ℝ≥0) (U : Finset Site) (u v : Site) (y : ℝ) :=
  if pt L B U u v y = 0 then 0 else
    min ((logScale L B y ^ 2)⁻¹) (y * sigmaOff L (B y) U u v / pt L B U u v y)

private noncomputable abbrev src (L : ℕ) (B : ℝ → ℝ≥0) (U : Finset Site) (u v : Site) (y : ℝ) :=
  sigmaOff L (B y) U u v - coeff L B U u v y * pt L B U u v y / y

private noncomputable abbrev prop (L : ℕ) (x : ℝ) (B : ℝ → ℝ≥0) (U : Finset Site)
    (u v : Site) (y : ℝ) :=
  Real.exp (∫ z in y..x, coeff L B U u v z / z)

private noncomputable abbrev maj (L : ℕ) (B : ℝ → ℝ≥0) (C : ℝ) (u v : Site) (y : ℝ) :=
  C * logScale L B y ^ 4 * markedKernel L (B y) (v - u)

private noncomputable abbrev full (L : ℕ) (x : ℝ) (B : ℝ → ℝ≥0) (U : Finset Site)
    (u v : Site) (y : ℝ) := prop L x B U u v y * src L B U u v y

private noncomputable abbrev part (L : ℕ) (x : ℝ) (B : ℝ → ℝ≥0) (A : ℝ)
    (g : Finset Site → Site → ℝ → Site → ℝ) (U : Finset Site) (u v : Site) (y : ℝ) :=
  prop L x B U u v y * (src L B U u v y *
    (maj L B A u v y / (maj L B A u v y + g U u y v)))

variable {L : ℕ} {a x : ℝ} {B D : ℝ → ℝ≥0}

private theorem prop_eq (he : EqOn D B (Icc a x)) (U : Finset Site) (u v : Site) :
    EqOn (prop L x D U u v) (prop L x B U u v) (Icc a x) := by
  intro y hy
  unfold prop
  apply congrArg Real.exp
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hy.2]
  intro z hz
  simp only [coeff, pt, logScale, he (show z ∈ Icc a x from ⟨hy.1.trans hz.1, hz.2⟩)]

private theorem full_eq (he : EqOn D B (Icc a x)) (U : Finset Site) (u v : Site) :
    EqOn (full L x D U u v) (full L x B U u v) (Icc a x) := by
  intro y hy
  rw [full, full, prop_eq he U u v hy]
  simp only [src, coeff, pt, logScale, he hy]

private theorem part_eq (he : EqOn D B (Icc a x)) (A : ℝ)
    (g : Finset Site → Site → ℝ → Site → ℝ) (U : Finset Site) (u v : Site) :
    EqOn (part L x D A g U u v) (part L x B A g U u v) (Icc a x) := by
  intro y hy
  rw [part, part, prop_eq he U u v hy]
  simp only [src, coeff, pt, logScale, maj, he hy]

private theorem variation (hax : a ≤ x) (he : EqOn D B (Icc a x)) (U : Finset Site) (u v : Site)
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
    simp only [coeff, pt, logScale, he (Ioc_subset_Icc_self hy)]
  · have hh := h.2.2
    rw [intervalIntegral.integral_congr hF, prop_eq he U u v (left_mem_Icc.mpr hax)] at hh
    simpa only [pt, he (left_mem_Icc.mpr hax), he (right_mem_Icc.mpr hax)] using hh

private theorem continuous_prop (hax : a ≤ x) {U : Finset Site} {u v : Site}
    (h : IntervalIntegrable (fun y => coeff L B U u v y / y) volume a x) :
    ContinuousOn (prop L x B U u v) (Icc a x) := by
  rw [← uIcc_of_le hax]
  exact (intervalIntegral.continuousOn_primitive_interval_left
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr h.def')).rexp

private theorem maj_nonneg {C : ℝ} (hC : 0 < C) (u v : Site) (y : ℝ) :
    0 ≤ maj L B C u v y :=
  mul_nonneg (mul_nonneg hC.le (by positivity))
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private theorem maj_mono {C I : ℝ} (h : I ≤ C) (u v : Site) (y : ℝ) :
    maj L B I u v y ≤ maj L B C u v y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private theorem rescale {A : ℝ} (hA : 0 < A) (C : ℝ) (u v : Site) :
    (fun y => C / A * maj L B A u v y) = maj L B C u v := by
  funext y
  simp only [maj, ← mul_assoc, div_mul_cancel₀ _ hA.ne']

end Auxiliary351

open Auxiliary351

set_option linter.unusedVariables false in
/-- The two-point decomposition, block bounds and incoming estimate share the same clipped coefficient
and exceptional majorant. Partial blocks may start anywhere between max(x₀,z/2) and z. H1 and H2
supply the early energy and Fourier inputs.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem deleted_two_point_positive_source_decomposition_of_inputs
    (h_deleted_two_point_positive_variation :
    ∀ (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2))
    (h_clipped_deleted_source_bounds :
    ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v))
    (h_dyadic_deleted_source_block_bounds :
    ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (C * (H x) ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (h_incoming_two_point_positive_mixture :
    ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
        ((∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)) ∧
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (C * (H x) ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)) ∧
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z := by
  let Q := P + 1 + W * 3
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨tv, htv, hv⟩ := h_deleted_two_point_positive_variation W hW Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨td, htd, hd⟩ := h_dyadic_deleted_source_block_bounds W hW Q hQ Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨ti, hti, hi⟩ := h_incoming_two_point_positive_mixture W hW P hP Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min tv (min td ti), lt_min htv (lt_min htd hti), ?_⟩
  intro t ht ht' Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm Cf
    cut pair tail piv source trace splitCost env
  obtain ⟨htv', hdi⟩ := le_min_iff.mp ht'
  obtain ⟨htd', hti'⟩ := le_min_iff.mp hdi
  obtain ⟨Nv, hv'⟩ := hv t ht htv' Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm Cf
    cut pair tail piv source trace splitCost env
  obtain ⟨A, hA, Nd, hd'⟩ := hd t ht htd' Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm Cf
    cut pair tail piv source trace splitCost env
  obtain ⟨I, hI, Ni, hi'⟩ := hi t ht hti' Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm Cf
    cut pair tail piv source trace splitCost env
  obtain ⟨Ns, hs⟩ := scales (δ := δ) (M := M) (K := K) (K' := K') (P := P) hc₀ hc₀1 hW
  let C := max A (2 * I)
  have haC : A ≤ C := le_max_left _ _
  have hiC : 2 * I ≤ C := le_max_right _ _
  have hIC : I ≤ C := (le_trans (by linarith only [hI] : I ≤ 2 * I) hiC)
  refine ⟨C, hA.trans_le haC, max (max Nv Nd) (max Ni Ns), ?_⟩
  intro L hL T hist β hβ ht₀ hT x v₀ x₀
  obtain ⟨hL₁, hsc⟩ := hs L (by omega)
  obtain ⟨hlam, hlam4, hsmall, hx, hξ, hwin⟩ := hsc T hist.1 β hβ ht₀ hT
  have hx₀ : 0 < x₀ := mul_pos (Real.rpow_pos_of_pos hlam _) hx
  have hxx : x₀ ≤ x := mul_le_of_le_one_left hx.le
    (Real.rpow_le_one hlam.le (by linarith only [hlam4]) hW.le)
  obtain ⟨B, hBx, hBc, hB, i, hir, hib, hit, μ, hμ, hmass, hmix⟩ :=
    hi' L (by omega) T hist β hβ ht₀ hT
  obtain ⟨V, -, -, hV, hvf, hve⟩ := hv' L (by omega) T hist β hβ ht₀ hT
  obtain ⟨D, -, -, hD, g, hgr, -, hblocks⟩ := hd' L (by omega) T hist β hβ ht₀ hT
  have hev : Set.EqOn V B (Set.Icc x₀ x) := fun y hy =>
    inverse_eq hL₁ hβ (hV y hy).1 (hB y hy).1 ((hV y hy).2.1.trans (hB y hy).2.1.symm)
  have hed : Set.EqOn D B (Set.Icc x₀ x) := fun y hy =>
    inverse_eq hL₁ hβ (hD y hy).1 (hB y hy).1 ((hD y hy).2.1.trans (hB y hy).2.1.symm)
  have hvar (U u v) := variation (L := L) hxx hev U u v (hvf U u v)
  have he (U u v y) (hy : y ∈ Set.Icc x₀ x) :
      1 ≤ prop L x B U u v y ∧ prop L x B U u v y ≤ 2 :=
    (prop_eq (L := L) hev U u v hy) ▸ hve U u v y hy
  have hw (y) (hy : y ∈ Set.Icc x₀ x) :=
    hwin (B y) (hB y hy).1 (hB y hy).2.2 (hy.1.trans_eq (hB y hy).2.1.symm)
  have hr (U u y) (hy : y ∈ Set.Icc x₀ x) :
      (∀ v, 0 ≤ g U u y v) ∧ scaledNorm L (B y) 2 (g U u y) ≤
        ENNReal.ofReal (A * flowLambda L (B y) ^ Q) := by
    rw [← hed hy]
    exact hgr U u y hy
  have hgood (U u v) : IntervalIntegrable (part L x B A g U u v) volume x₀ x := by
    refine IntervalIntegrable.congr ((part_eq (L := L) hed A g U u v).mono ?_) ?_
    · rw [Set.uIoc_of_le hxx]
      exact Set.Ioc_subset_Icc_self
    · refine stitch hx₀ hxx ?_
      intro z hz l hl
      obtain ⟨_, -, -, hb⟩ := hblocks z hz
      exact (hb l hl U u v).2.1
  have rows (U u) := Auxiliary351.merge hx₀ hxx hξ hA hI hiC hP hW hlam hlam4 hsmall hw
    (prop L x B U u) (src L B U u) (maj L B A u) (i U u) (g U u)
    (fun v => major_meas hBc L A (v - u))
    (fun v => continuous_prop hxx (hvar U u v).1)
    (fun v => (hvar U u v).2.1) (hgood U u)
    (fun v y hy => ⟨⟨zero_lt_one.trans_le (he U u v y hy).1, (he U u v y hy).2⟩,
      (hib U u v y hy).1, maj_nonneg hA u v y⟩) (hir U u) (hr U u) (hit U u)
  choose err herr using rows
  refine ⟨B, hBx, hBc, hB, err, ?_, ?_, ⟨hvar, he⟩, ?_, fun U u => (herr U u).2.1,
    μ, hμ, ?_, ?_⟩
  · intro U u y hy
    exact ⟨fun v => ((hir U u y hy).1 v).trans (((herr U u).1 y hy).1 v),
      ((herr U u).1 y hy).2⟩
  · intro U u v y hy
    obtain ⟨hb, hbs, hb', hs'⟩ := hib U u v y hy
    have hm := maj_mono (L := L) (B := B) hIC u v y
    have hi'' := ((herr U u).1 y hy).1 v
    exact ⟨hb, hbs, hb'.trans (add_le_add hm hi''),
      hs'.trans (add_le_add (add_le_add le_rfl hm) hi'')⟩
  · intro z hz
    obtain ⟨k, hk, hkn, hk'⟩ := hblocks z hz
    refine ⟨k, hk, ?_, ?_⟩
    · have hxB := hed (Set.right_mem_Icc.mpr hxx)
      change _ ≤ ENNReal.ofReal (A * Real.log (1 / flowLambda L (D x)) ^ 4 * z) at hkn
      rw [hed hz, hxB] at hkn
      exact hkn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haC (by positivity)) (hx₀.le.trans hz.1)))
    · intro l hl U u v
      have hl' : x₀ ≤ l := (le_max_left _ _).trans hl.1
      have hlx : l ∈ Set.Icc x₀ x := ⟨hl', hl.2.trans hz.2⟩
      have sub : Set.uIcc l z ⊆ Set.Icc x₀ x := by
        rw [Set.uIcc_of_le hl.2]
        exact Set.Icc_subset_Icc hl' hz.2
      have sub' : Set.uIcc l z ⊆ Set.uIcc x₀ x := by rwa [Set.uIcc_of_le hxx]
      have hb := hk' l hl U u v
      have hF := (full_eq (L := L) hed U u v).mono sub
      have hG := (part_eq (L := L) hed A g U u v).mono sub
      have hblock := intervalIntegral.integral_congr (μ := volume) hF
      have hpart := intervalIntegral.integral_congr (μ := volume) hG
      have hg := (herr U u).2.2.2 v
      dsimp only at hg
      have hres (y) : C / A * maj L B A u v y = maj L B C u v y :=
        congrFun (rescale hA C u v) y
      simp only [hres] at hg
      have hint := hg.1.mono_set sub'
      have hgi := (hgood U u v).mono_set sub'
      have hmono := intervalIntegral.integral_mono_on hl.2 hint hgi
        (fun y hy => hg.2 y ⟨hl'.trans hy.1, hy.2.trans hz.2⟩)
      have hτz : pt L D U u v z = pt L B U u v z := by rw [pt, pt, hed hz]
      have hτl : pt L D U u v l = pt L B U u v l := by rw [pt, pt, hed hlx]
      have htau : 2 * (pt L D U u v z - pt L D U u v l) =
          2 * (pt L B U u v z - pt L B U u v l) := by rw [hτz, hτl]
      exact ⟨(hvar U u v).2.1.mono_set sub', hint,
        hb.2.2.1.trans_eq hblock, hblock.ge.trans (hb.2.2.2.1.trans_eq htau),
        htau.ge.trans (hb.2.2.2.2.1.trans_eq (congrArg (2 * ·) hτz)),
        hmono.trans (hpart.ge.trans hb.2.2.2.2.2)⟩
  · have hh : 0 ≤ logScale L B x := by
      rw [logScale, hBx]
      exact Real.log_nonneg ((one_le_div hlam).mpr (by linarith only [hlam4]))
    exact hmass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hIC (pow_nonneg hh _)))
  · intro z
    exact ⟨(hmix z).1, (hmix z).2.trans (add_le_add le_rfl ((herr ∅ 0).2.2.1 z))⟩

end Z6
