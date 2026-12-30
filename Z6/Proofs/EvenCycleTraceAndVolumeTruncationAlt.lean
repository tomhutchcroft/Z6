module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAltAux
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Trace identity and volume truncation -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

open Auxiliary170

namespace Auxiliary2985.EvenCycleTraceAndVolumeTruncation

private noncomputable abbrev massOf {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :=
  raw L β (fun _ => 0) f t / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
private theorem reconstruct {m : ℕ} (d : Fin (2*m) → ℕ) :
    degrees (d ∘ even) (d ∘ odd) = d := by
  funext i
  simp only [degrees, ContactGraph.cycle, beq_iff_eq, Function.comp_apply]
  split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp [even, odd, half] <;> omega

private def bump {m : ℕ} (d : Fin (2*m) → ℕ) (Q : ℕ) (i j : Fin (2*m)) :=
  d j + if j = i ∧ d j ≠ 0 then Q else 0

private theorem atom_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (d : ι → ℕ) (Q : ℕ) {x ν : ℝ} (hx : 0 < x) :
    (∏ i, ENNReal.ofReal (z i ^ d i)) ≤
      (∏ i, if d i = 0 ∨ z i ≤ x ^ (-ν) then ENNReal.ofReal (z i ^ d i) else 0) +
      ENNReal.ofReal (x ^ (ν * Q)) * ∑ i, ∏ j, ENNReal.ofReal (z j ^ (d j +
        if j = i ∧ d j ≠ 0 then Q else 0)) := by
  classical
  by_cases h : ∀ i, d i = 0 ∨ z i ≤ x ^ (-ν)
  · simp [h]
  push Not at h
  obtain ⟨i,hd,hgt⟩ := h
  have he j : ENNReal.ofReal (z j ^ (d j + if j = i ∧ d j ≠ 0 then Q else 0)) =
      ENNReal.ofReal (z j ^ d j) * (if j = i then ENNReal.ofReal (z j ^ Q) else 1) := by
    by_cases hj : j = i <;> simp [hj, hd, pow_add, ENNReal.ofReal_mul (pow_nonneg (hz _) _)]
  have hcost : 1 ≤ x ^ (ν * Q) * z i ^ Q := by
    rw [Real.rpow_mul_natCast hx.le, ← mul_pow]
    apply one_le_pow₀
    rw [← inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hx _), ← Real.rpow_neg hx.le]
    exact hgt.le
  apply le_add_left
  refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum (f := fun i => ∏ j,
    ENNReal.ofReal (z j ^ (d j + if j = i ∧ d j ≠ 0 then Q else 0))) (fun _ _ => zero_le) (Finset.mem_univ i)) _)
  simp_rw [he, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  exact le_mul_of_one_le_right' (by simpa using ENNReal.ofReal_le_ofReal hcost)

private noncomputable abbrev cutMark {m : ℕ} (L : ℕ) (β : ℝ≥0) (ν : ℝ)
    (d : Fin (2*m) → ℕ) (i : Fin (2*m)) (A : Finset Site) :=
  if d i = 0 ∨ normalizedVolume L β A ≤ flowLambda L β ^ (-ν) then volumeMark L β (d i) A else 0
private theorem mass_tail {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (hx : 0 < flowLambda L β)
    (d : Fin (2*m) → ℕ) (ν : ℝ) (Q : ℕ) (t : Fin m → ℕ → ℝ≥0) :
    massOf L β (fun i => volumeMark L β (d i)) t - massOf L β (cutMark L β ν d) t ≤
      ENNReal.ofReal (flowLambda L β ^ (ν * Q)) * ∑ i, massOf L β (fun j => volumeMark L β (bump d Q i j)) t := by
  classical
  let w (A : Tuple m) := atomWeight L β t A / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
  let F (f : Fin (2*m) → Finset Site → ℝ≥0∞) (A : Tuple m) := w A * ∏ i, f i (A i)
  have hF f : massOf L β f t = ∑' A, F f A := by
    simp only [massOf, raw_atomic, pow_zero, one_mul, div_eq_mul_inv, ← ENNReal.tsum_mul_right, F, w]
    exact tsum_congr fun A => mul_right_comm .. 
  let U := fun i => volumeMark L β (d i)
  let C := cutMark L β ν d
  let V := fun i j => volumeMark L β (bump d Q i j)
  let c := ENNReal.ofReal (flowLambda L β ^ (ν * Q))
  have hpoint (A : Tuple m) : F U A ≤ F C A + c * ∑ i, F (V i) A := by
    dsimp only [F]
    rw [← Finset.mul_sum, mul_left_comm c, ← mul_add]
    apply mul_le_mul_right
    let z (i : Fin (2*m)) := normalizedVolume L β (A i)
    have hz (i) : 0 ≤ z i := div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simpa only [U, C, V, c, cutMark, volumeMark, bump, z] using atom_tail z hz d Q (ν := ν) hx
  apply tsub_le_iff_left.mpr
  change massOf L β U t ≤ massOf L β C t + c * ∑ i, massOf L β (V i) t
  simpa only [hF, tsum_add, ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] using tsum_le_tsum hpoint

private structure Estimates {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) (C : ℝ) : Prop where
  series : ∀ θ j A B, Summable (term L β θ (b j) (t j) A B)
  words : ∀ θ, Summable (word L β a b t θ)
  integrable : Integrable (fun θ => ∑' A, word L β a b t θ A) (nuMeasure L β)
  finite : volumeMass L β a b t < ⊤
  trace : (alternatingCycleMeasure L β m (degrees a b) (fun i n => t (half i) n) : ℂ) =
    (∫ θ, ∑' A, word L β a b t θ A ∂nuMeasure L β) / (continuumC4 : ℂ)
  bound : ∀ i j, i ≠ j → (a i = 0 ∧ b i = 0 ∧ ∀ n, t i n = 1) →
    (a j = 0 ∧ b j = 0 ∧ ∀ n, t j n = 1) → volumeMass L β a b t ≤
      ENNReal.ofReal (C * flowLambda L β ^ (-(0.287 * rankExponent m)))

end Auxiliary2985.EvenCycleTraceAndVolumeTruncation

open Auxiliary2985.EvenCycleTraceAndVolumeTruncation

set_option linter.unusedVariables false in
/-- The trace is the absolutely summable cyclic kernel product and the cutoff discards the upper tails
of marked shapes.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem even_cycle_trace_and_volume_truncation_of_inputs
    (h_alternating_volume_block_hilbert_schmidt : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (a b c : ℕ) (r : ℕ), 18 ≤ r → Even r →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ b
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ b)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * a) * z C ^ (2 * b))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * a)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ a * block θ f test A C * (Z C : ℂ) ^ c‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ))))
    (h_global_operator_norm_and_square_integral : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ k, op β k (B β) ≤ 33 / 32) ∧
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (m : ℕ) [NeZero m] (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ D > (0 : ℝ), ∀ (a b : Fin m → ℕ) (ν P : ℝ), 0 < ν → 0 < P →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ test : Fin m → ℕ → ℝ≥0, (∀ j n, test j n ≤ 1) →
          let fe := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ a j)
          let fo := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ b j)
          let H := fun θ j (A C : Sh) => ((Z A : ℂ) ^ a j) *
            block θ (fun E => (Z E : ℂ) ^ b j) (test j) A C
          let cap := flowLambda L β ^ (-ν)
          let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => if k j = 0 ∨ Z A ≤ cap
            then ENNReal.ofReal (Z A ^ k j) else 0
          let ordinary := Finset.univ.filter fun j => a j = 0 ∧ b j = 0 ∧ ∀ n, test j n = 1
          (∀ θ j A C, Summable (term θ (fun E => (Z E : ℂ) ^ b j) (test j) A C)) ∧
          (∀ θ, Summable (wordTerm (H θ))) ∧ Integrable (fun θ => tr (H θ)) (nuMeasure L β) ∧
          mass fe fo test < ⊤ ∧
          (ordinaryMass a b test : ℂ) = (∫ θ, tr (H θ) ∂nuMeasure L β) / (continuumC4 : ℂ) ∧
          ((Finset.univ.filter (fun j => 0 < a j)).card +
              (Finset.univ.filter (fun j => 0 < b j)).card ≤ 4 →
            2 ≤ ordinary.card →
            mass fe fo test ≤ ENNReal.ofReal (C * flowLambda L β ^ (-D)) ∧
            mass fe fo test - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C * flowLambda L β ^ P)) := by
  classical
  obtain ⟨_,_,Nm,hmom⟩ := h_stopped_normalized_volume_moments 1 δ M c₀ K K' hc₀ hc₁
  obtain ⟨τHS, hτHS, hHS⟩ := h_alternating_volume_block_hilbert_schmidt
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τOp, hτOp, hOp⟩ := h_global_operator_norm_and_square_integral
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τHS τOp, lt_min hτHS hτOp, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  have hτH : τe ≤ τHS := hτ.trans (min_le_left _ _)
  have hτO : τe ≤ τOp := hτ.trans (min_le_right _ _)
  obtain ⟨V, hV, No, ho⟩ := hOp τe hτe hτO
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨c,hc,_,_,_,_,_,_,Nw,hw⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₁
  -- This estimate will be applied to the original degrees and each tail moment.
  have hdata : ∀ a b : Fin m → ℕ, ∃ C > (0:ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T,
        EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ t : Fin m → ℕ → ℝ≥0,
        (∀ j n, t j n ≤ 1) → Estimates L β a b t C := by
    intro a b
    choose C hC N hN using fun j => hHS τe hτe hτH (a j) (b j) 0 18 le_rfl (by decide)
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    let U := ∑ k, C k
    have hU j : C j ≤ U := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ j)
    have hU' := (hC 0).trans_le (hU 0)
    have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
    refine ⟨(U ^ (1/2 : ℝ)) ^ (m-2) * V / continuumC4 * c ^ (-rankExponent m), by positivity,
      max (max Nm (max 1 No)) (max Nw (Finset.univ.sup N)), ?_⟩
    intro L hL T hT β hb ht ht' test htest
    have hmN : Nm ≤ L := (le_max_left ..).trans ((le_max_left ..).trans hL)
    have haux : max 1 No ≤ L := (le_max_right ..).trans ((le_max_left ..).trans hL)
    have hL1 : 1 ≤ L := (le_max_left ..).trans haux
    have hh j := hN j L ((Finset.le_sup (f := N) (Finset.mem_univ j)).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hL))) T hT β hb ht ht'
    have hglob := (ho L ((le_max_right ..).trans haux) T hT β hb ht ht').2
    have hwin := (hw L ((le_max_left ..).trans ((le_max_right ..).trans hL)) T hT.1).2.2 β hb
      (show entryS0 L / 2 ≤ flowTime L β by linarith [Auxiliary269.one_le_entryS0 hL1]) ht'
    have hunit : volumeBiased L β (fun _ => 1) = 1 := by
      have e := (hmom L hmN T hT.1 β hb ht ht' 1 le_rfl le_rfl).2.2
      simpa only [Nat.sub_self, pow_zero, volumeMoment_one, ← chiReal_coe, mul_one,
        div_self (chiReal_pos (L := L) (β := (β:ℝ)) (by simpa using hb)).ne', ENNReal.ofReal_one] using e
    let p := prob L β
    let Z := fun A : Finset Site => normalizedVolume L β A
    let H := fun θ j => kernel L β (a j) (b j) (test j) θ
    let R := fun j (A : Shape) => attachmentRow L β
      (fun _ E => ENNReal.ofReal (normalizedVolume L β E ^ b j)) A.val
    let r := fun j (A : Shape) => ENNReal.ofReal (Z A ^ a j) * ENNReal.ofReal (flowG L β)⁻¹ * R j A
    -- A row majorant gives word summability at every rank, including m = 1.
    have hZ (A : Shape) : 0 ≤ Z A :=
      div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hr (j : Fin m) : (∑' A, p A * (r j A)^2) < ⊤ := by
      have hbnd := ((hh j).2 0 (test j) (htest j)).2.2
      have h := hbnd.1.trans_lt (hbnd.2.trans_lt ENNReal.ofReal_lt_top)
      have hg := (Auxiliary243.flowG_pos hL1 hb).le
      have heq (A : Shape) : p A * (r j A)^2 =
          ENNReal.ofReal (flowG L β ^ (-(2 : ℤ))) *
            (p A * ENNReal.ofReal (Z A ^ (2 * a j)) * R j A ^ 2) := by
        simp only [r, mul_pow, zpow_neg]
        change _ = ENNReal.ofReal ((flowG L β ^ (2 : ℕ))⁻¹) * _
        rw [← inv_pow]
        rw [mul_comm 2 (a j), pow_mul, ENNReal.ofReal_pow (pow_nonneg (hZ A) _),
          ENNReal.ofReal_pow (inv_nonneg.mpr hg)]
        ring
      simp_rw [heq, ENNReal.tsum_mul_left]
      simpa only [Nat.mul_zero, pow_zero, ENNReal.ofReal_one, hunit, mul_one] using h
    have hbound θ j (A B : Shape) : ‖H θ j A B‖ₑ ≤ r j A := by
      rw [show H θ j A B = _ from rfl, eNorm_mul, norm_volume]
      dsimp only [r]
      rw [mul_assoc]
      refine mul_le_mul_right (le_trans ?_ ((hh j).1 A B)) _
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (((hh j).2 θ (test j) (htest j)).1 A B).2
    have hs θ j (A B : Shape) := (((hh j).2 θ (test j) (htest j)).1 A B).1
    have hcont j (A B : Shape) : Continuous fun θ => H θ j A B := by
      apply continuous_const.mul
      simp only [term, mul_div_assoc]
      apply continuous_block (fun z => markedContactKernel L β
        (fun η E x y => finLift (fun E => (Z E : ℂ) ^ b j) E * (test j (pivotalDist η x y) : ℂ))
        A.val (z +ᵥ B.val) / ((flowG L β ^ 2 * chiReal L β * A.val.card * B.val.card : ℝ) : ℂ))
      simpa only [mul_div_assoc] using hs 0 j A B
    have hprob : ∑' A, p A = 1 := by simpa only [prob_eval hb, mul_one] using hunit
    have hword := continuous_cycle_word hprob hcont r hr hbound
    obtain ⟨hfin,hord,hid⟩ := fixed_trace hL1 hb hwin.1 a b test htest (hs 0) (hword.1 0)
    refine ⟨hs, hword.1, hword.2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      hfin, (congrArg Complex.ofReal hord).trans hid, ?_⟩
    intro i j hij hi hj
    apply mass_power hb a b test i j hij hi hj hU' hV hc (Auxiliary269.stopped_facts hL1 hb hwin.1).2.1
      hwin.2.2.2.1 hglob _ hfin hid
    intro θ k
    obtain ⟨h₁,h₂,h₃⟩ := ((hh k).2 θ (test k) (htest k)).2
    have he := h₁.trans (h₂.trans h₃)
    simp only [pow_zero, mul_one] at he
    exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hU k) (zpow_nonneg (Auxiliary243.flowG_pos hL1 hb).le _)))
  let D := 0.287 * rankExponent m
  have hD : 0 < D := by dsimp [D, rankExponent]; positivity
  refine ⟨D, hD, ?_⟩
  intro a b ν P hν hP
  -- Raising the degree at one marked vertex absorbs the cutoff loss.
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((P+D)/ν)
  let d := degrees a b
  let A := fun i => bump d Q i ∘ even
  let B := fun i => bump d Q i ∘ odd
  obtain ⟨C,hC,N,hN⟩ := hdata a b
  choose V hV N' hN' using fun i => hdata (A i) (B i)
  obtain ⟨Ne,he⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  let U := C + ∑ i, V i
  have hVU : (∑ i, V i) ≤ U := le_add_of_nonneg_left hC.le
  have hCU : C ≤ U := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hV i).le)
  refine ⟨U, hC.trans_le hCU, max (max 1 Ne) (max N (Finset.univ.sup N')), ?_⟩
  intro L hL T hT β hb hs heT Sh pr Z tm bl graph root half' deg ord mass wt tr t ht fe fo H cap cut ords
  have hL1 : 1 ≤ L := (le_max_left ..).trans ((le_max_left ..).trans hL)
  have hE := hN L ((le_max_left ..).trans ((le_max_right ..).trans hL)) T hT β hb hs heT t ht
  have hE' i := hN' i L ((Finset.le_sup (f := N') (Finset.mem_univ i)).trans
    ((le_max_right ..).trans ((le_max_right ..).trans hL))) T hT β hb hs heT t ht
  have hm (F : ℕ → Finset Site → ℝ≥0∞) :
      mass (fun j => F (a j)) (fun j => F (b j)) t = massOf L β (fun i => F (d i)) t := by
    dsimp only [mass, massOf, raw]
    congr 2
    funext η A ℓ v
    apply Finset.prod_congr rfl
    intro i _
    cases e : (ContactGraph.cycle m).odd i <;> simp [rowTest, d, degrees, half, half', e]
  have hmass : mass fe fo t = volumeMass L β a b t := hm (volumeMark L β)
  have hcut : mass (cut a) (cut b) t = massOf L β (cutMark L β ν d) t :=
    hm (fun n A => if n = 0 ∨ Z A ≤ cap then volumeMark L β n A else 0)
  refine ⟨hE.series, hE.words, hE.integrable, hmass ▸ hE.finite, hE.trace, ?_⟩
  intro _ ho
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp ho
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  rw [hmass, hcut]
  refine ⟨(hE.bound i j hij hi' hj').trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCU (Real.rpow_nonneg (le_of_lt ?_) _))), ?_⟩
  · exact (Auxiliary269.stopped_facts hL1 hb (Auxiliary269.lambda_le_of_stopped hL1 hT.1 hb hs heT).1).2.1
  let x := flowLambda L β
  have hent := Auxiliary269.lambda_le_of_stopped hL1 hT.1 hb hs heT
  have hx : 0 < x := (Auxiliary269.stopped_facts hL1 hb hent.1).2.1
  have hx1 : x ≤ 1 := hent.2.trans (he L ((le_max_right ..).trans ((le_max_left ..).trans hL)) hL1)
  have hboost p : massOf L β (fun k => volumeMark L β (bump d Q p k)) t ≤ ENNReal.ofReal (V p * x ^ (-D)) := by
    have hg k (hk : a k = 0 ∧ b k = 0 ∧ ∀ n, t k n = 1) :
        A p k = 0 ∧ B p k = 0 ∧ ∀ n, t k n = 1 := by
      simp [A, B, bump, d, degrees_even, degrees_odd, hk]
    have h := (hE' p).bound i j hij (hg _ hi') (hg _ hj')
    simpa only [volumeMass, massOf, A, B, reconstruct, x, D] using h
  apply (mass_tail L β hx d ν Q t).trans
  apply (mul_le_mul_right (Finset.sum_le_sum (fun p _ => hboost p)) _).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (hV p).le (Real.rpow_nonneg hx.le _)),
    ← Finset.sum_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm, ← Real.rpow_add hx]
  refine mul_le_mul hVU (Real.rpow_le_rpow_of_exponent_ge hx hx1 ?_) (Real.rpow_nonneg hx.le _) (hC.trans_le hCU).le
  have := (div_le_iff₀ hν).mp hQ
  linarith [mul_comm ν (Q:ℝ)]

end Z6

end
