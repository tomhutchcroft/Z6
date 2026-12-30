module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ChiBijection
import Z6.Assembly.MomentGenerator
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux2
import Z6.Proofs.DyadicAttachmentRowMassOfInputs

/-! # The dyadic attachment row mass -/

public section

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Θ is implemented by an arbitrary fixed positive power loss. The attachment profile sums the same
deleted positive block as in the paper, including a shortened end block when present. (H1) and (H2)
supply the early energy and Fourier inputs.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem dyadic_attachment_row_mass_of_inputs_v2
    (h_deleted_two_point_positive_source_decomposition :
      ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_stopped_normalized_volume_moments :
      ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_earlier_exploration_general_test_bound :
      ∀ (W : ℝ) (hW : 0 < W) (m : ℝ) (hm : 1 ≤ m) (ρ : ℝ) (hρ : 0 < ρ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
    ∃ Cρ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
        flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
    ∀ (Mg Λ : ℝ), 0 < Mg → 1 ≤ Λ →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy g p.1 p.2
      ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
      (∫⁻ p, finLift (fun C =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
            ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
              ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
      eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
      ENNReal.ofReal (zetaReal L β) *
        (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
        ENNReal.ofReal (Λ * chiReal L β * Mg)) →
      eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal
        (C * flowG L β * chiReal L βy * Mg * flowLambda L β ^ (-2 * ρ) +
          Cρ * Λ ^ 2 * chiReal L β * Mg *
            flowLambda L β ^ (((n : ℝ) - 1) * ρ / (2 * m))))
    (h_dyadic_deleted_source_block_bounds :
      ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
      let x₀ := flowLambda L β ^ (48 : ℝ) * x
      ∀ B : ℝ → ℝ≥0, B x = β → ContinuousOn B (Set.Icc x₀ x) →
      (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
        entryS0 L / 2 ≤ flowTime L (B y)) →
      let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
      ∀ z ∈ Set.Icc x₀ x, ∀ l ∈ Set.Icc (max x₀ (z / 2)) z,
      let u := z / x
      let s := fun (A : Finset (Fin 6 → ℤ)) (v : (Fin 6 → ℤ)) =>
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
          ENNReal.ofReal (∫ y in l..z, E A i v y * b A i v y)
      volumeBiased L β (finLift fun A => ∑' v, s A v) ≤
        ENNReal.ofReal (C * flowLambda L β ^ (-ε) * flowG L β * z * zetaReal L β) := by
  clear h_deleted_two_point_positive_source_decomposition
  -- The exploration exponent: `(n - 1) ρ / 2 ≥ 49` with `ρ = ε / 2`.
  let n : ℕ := ⌈196 / ε⌉₊ + 2
  have hn2 : 2 ≤ n := by omega
  have hexpo : (49 : ℝ) ≤ ((n : ℝ) - 1) * (ε / 2) / (2 * 1) := by
    have hnR : (n : ℝ) = (⌈196 / ε⌉₊ : ℝ) + 2 := by push_cast [n]; ring
    have h1 : 196 / ε ≤ (⌈196 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 196 ≤ (⌈196 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).1 h1
    rw [hnR]
    nlinarith
  obtain ⟨τd, hτd, hblocks⟩ := h_dyadic_deleted_source_block_bounds 48 (by norm_num) 1 one_pos
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨Ce, hCe, hexpn⟩ :=
    h_earlier_exploration_general_test_bound 48 (by norm_num) 1 le_rfl (ε / 2) (by positivity)
      δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨Cρ, hCρ, Le, hexp⟩ := hexpn n hn1
  obtain ⟨Cv, hCv, Lv, hmom⟩ := h_stopped_normalized_volume_moments (n + 1) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, _, _, _, _, _, _, Lw, hwindow⟩ :=
    stopped_scale_window 48 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀1
  refine ⟨τd, hτd, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cd, -, Ld, hdel⟩ := hblocks τe hτe hτe₀ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  let Cm : ℝ := max Cv 1
  have hCm1 : 1 ≤ Cm := le_max_right _ _
  have hCvm : Cv ≤ Cm := le_max_left _ _
  have hCm0 : 0 < Cm := one_pos.trans_le hCm1
  let C₁ : ℝ := 2 * (Ce * Cm + Cρ * (Cm ^ 2) ^ 2 * Cm / c)
  let C₂ : ℝ := 4 * (2 * Cv + 1)
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, max (max 1 ⌈c₀⁻¹⌉₊) (max Ld (max Le (max Lv Lw))), ?_⟩
  intro L hL T hstanding β hβ hs hT x x₀ B hBx hBcont hB τ σ H a b E z hz l hl u s
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLd : Ld ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLe : Le ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hL
  have hLv : Lv ≤ L := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hL
  have hLw : Lw ≤ L := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hL
  have hEH : EntryHistory L δ M c₀ K K' T := hstanding.1
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβr
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    exact (show entryS0 L / 2 ≤ entryS0 L by
      unfold entryS0; nlinarith [sq_nonneg (entryR L)]).trans hs
  have hscales := (hwindow L hLw T hEH).2.2 β hβ hhalf hT
  have hβpos : 0 < (β : ℝ) := by linarith [hscales.1]
  have hd : 0 < flowLambda L β := flowLambda_pos hL1 hβpos hβr
  have hd1 : flowLambda L β ≤ 1 := (Auxiliary242.lambda_le_one hL1 hLc hEH hβ hs hT).2
  have hcG : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β := hscales.2.2.2.1
  have hG : 0 < flowG L β := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hcG
  have hζ : 0 < zetaReal L β := one_pos.trans_le (one_le_zetaReal hβr)
  have hdG : flowLambda L β ≤ flowG L β / c := by
    rw [le_div_iff₀ hc]
    have h := Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (0.287 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    nlinarith
  have hdε : 1 ≤ flowLambda L β ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hz0 : 0 < z := (mul_pos (Real.rpow_pos_of_pos hd _) hχ).trans_le hz.1
  have hsub {b' : ℝ≥0} (hb : b' ≤ β) : ENNReal.ofReal (b' : ℝ) < criticalIntensity L := by
    have := (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
    simpa using this
  -- The volume moments at the terminal intensity.
  have hmomβ := hmom L hLv T hEH β hβ hs hT
  have hvb (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (k - 1)) ≤
        ENNReal.ofReal Cv := by
    obtain ⟨-, hz, he⟩ := hmomβ k hk1 hkn
    rw [he]
    exact ENNReal.ofReal_le_ofReal hz
  have hvb1 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)) ≤
      ENNReal.ofReal Cv := by simpa using hvb 2 (by norm_num) (by omega)
  have hvb2 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal Cv := by simpa using hvb 3 (by norm_num) (by omega)
  -- The block bound, transported from the path of the input.
  obtain ⟨B', -, -, hB', _, -, -, hblkB⟩ := hdel L hLd T hstanding β hβ hs hT
  have hsame (y : ℝ) (hy : y ∈ Set.Icc x₀ x) : B y = B' y := by
    apply NNReal.eq
    exact (chi_bijection hL1).1.injOn ⟨(B y).coe_nonneg, hsub (hB y hy).1⟩
      ⟨(B' y).coe_nonneg, hsub (hB' y hy).1⟩ ((hB y hy).2.1.trans (hB' y hy).2.1.symm)
  have hblock (A : Finset (Fin 6 → ℤ)) (i v : Fin 6 → ℤ) :
      ENNReal.ofReal (Auxiliary2098.blockInt L x l z B A i v) ≤ 2 * twoPointOff L (B z) A i v := by
    obtain ⟨k, -, -, hk⟩ := hblkB z hz
    obtain ⟨-, -, -, h1, h2, -⟩ := hk l hl A i v
    have h12 : Auxiliary2098.blockInt L x l z B' A i v ≤
        2 * (twoPointOff L (B' z) A i v).toReal := h1.trans h2
    rw [Auxiliary2098.blockInt_congr hsame ((le_max_left _ _).trans hl.1) hl.2 hz.2, hsame z hz]
    refine (ENNReal.ofReal_le_ofReal h12).trans (le_of_eq ?_)
    have hfin : twoPointOff L (B' z) A i v ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin]
    norm_num
  have hstep := Auxiliary2098.row_le hβ hblock
  refine le_trans hstep ?_
  have hBz := hB z hz
  have hfinal : C₁ * flowLambda L β ^ (-ε) * flowG L β * z * zetaReal L β +
      C₂ * flowLambda L β ^ (-ε) * flowG L β * z * zetaReal L β =
      (C₁ + C₂) * flowLambda L β ^ (-ε) * flowG L β * z * zetaReal L β := by ring
  have hQ : 0 ≤ flowLambda L β ^ (-ε) * flowG L β * z * zetaReal L β := by positivity
  rw [← hfinal]
  by_cases hu : z ≤ x / 2
  · -- Early blocks: the earlier-intensity exploration with the constant test.
    have hzχ : chiReal L (B z) = z := hBz.2.1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hmn := hmomβ n (by omega) (by omega)
    have hmnr : (volumeMoment L β n).toReal ≤ Cv * (chiReal L β * zetaReal L β ^ (n - 1)) := by
      have h := hmn.2.1
      simp only at h
      rwa [div_le_iff₀ (by positivity)] at h
    have hH1 := Auxiliary2098.test_one hβ hζ (n := n) (by omega) hCm1 hCvm
      (by simpa using hvb (n + 1) (by omega) le_rfl)
    have hH2 := Auxiliary2098.test_two hL1 hβ hBz.1 hζ hχ (n := n) (by omega) hCv hCm1 hCvm hvb1
      hmn.1 hmnr
    have hH3 := Auxiliary2098.test_three hL1 hβ hBz.1 hζ hχ hCm1 hCvm hvb2
    have hH4 := Auxiliary2098.test_four hβ hζ hχ hCm1
    have hex : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L (B z) (fun _ => 1) p.1 p.2) (ENNReal.ofReal 1) (rootedLaw L β) ≤
        ENNReal.ofReal (Ce * flowG L β * chiReal L (B z) * (Cm * zetaReal L β) *
            flowLambda L β ^ (-2 * (ε / 2)) +
          Cρ * (Cm ^ 2) ^ 2 * chiReal L β * (Cm * zetaReal L β) *
            flowLambda L β ^ (((n : ℝ) - 1) * (ε / 2) / (2 * 1))) :=
      hexp L hLe T hEH β hβ hs hT (B z) hBz.1 hBz.2.2 (by rw [hzχ]; exact hz.1)
        (by rw [hzχ]; exact hu) (fun _ => 1) (Cm * zetaReal L β) (Cm ^ 2)
        (by positivity) (one_le_pow₀ hCm1) ⟨hH1, hH2, hH3, hH4⟩
    rw [hzχ, show -2 * (ε / 2) = -ε by ring, ← Auxiliary2098.vb_rate_eq hβ] at hex
    refine (mul_le_mul_of_nonneg_left hex zero_le).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    have hdE : flowLambda L β ^ (((n : ℝ) - 1) * (ε / 2) / (2 * 1)) ≤
        flowLambda L β ^ (48 : ℝ) * flowLambda L β := by
      calc _ ≤ flowLambda L β ^ (49 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hd1 hexpo
        _ = _ := by
          rw [show (49 : ℝ) = 48 + 1 by norm_num, Real.rpow_add hd, Real.rpow_one]
    have hχz : chiReal L β * flowLambda L β ^ (48 : ℝ) ≤ z := by
      have := hz.1
      simp only [x₀, x] at this
      linarith
    have h := Auxiliary2098.early_arith (Λ := Cm ^ 2) (Ce := Ce) hc hd.le hdG hG hz0 hζ hχ hCρ.le hCm0
      hdε hχz hdE
    simpa only [C₁, mul_assoc] using h
  · -- Late blocks: the full attachment rate, its mean and its variance.
    have hux : chiReal L β < 2 * z := by
      have := not_le.mp hu
      simp only [x] at this
      linarith
    have hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 :=
      (moment_generator hL1 hβ).2.1
    have heta : eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
      have h := (hEH.1.2.2.2 (β : ℝ) β.coe_nonneg hβr hhalf hT).2.2.2.1
      simp only [Real.toNNReal_coe] at h
      exact (le_self_add.trans (le_self_add.trans h))
    have hlate := Auxiliary2098.late_bound hL1 hβ hBz.1 hG hζ hχ hmean hvb1 hvb2 heta
    refine (mul_le_mul_of_nonneg_left hlate zero_le).trans ?_
    rw [← ENNReal.ofReal_add hCv.le hCv.le, ← ENNReal.ofReal_add (by positivity) hd.le,
      ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    have h := Auxiliary2098.late_arith hG hz0 hζ hCv hd.le hd1 hdε hux
    simpa only [C₂, mul_assoc] using h

end Z6
