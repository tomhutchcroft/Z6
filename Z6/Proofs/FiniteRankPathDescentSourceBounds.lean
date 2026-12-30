module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.TripleContactPairMoments

/-!
# Stationary source bounds for the finite path hierarchy

The finite-rank cycle laws control the forcing terms. The stopped rate bounds and
crude deficit estimates control the replacement of the perturbed coefficients.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private abbrev DescentRank := {N : ℕ // 2701 ≤ N ∧ Odd N}

private theorem descent_rank_nonempty (N : DescentRank) :
    (Finset.univ : Finset (Fin N.val)).Nonempty :=
  ⟨⟨0, by have := N.property.1; omega⟩, Finset.mem_univ _⟩

private theorem descent_top_rank_even (N : DescentRank) : Even (N.val + 3) := by
  obtain ⟨k, hk⟩ := N.property.2
  exact ⟨k + 2, by omega⟩

private theorem descent_mark_one_ne_zero (n : ℕ) : (1 : Fin (n + 2)) ≠ 0 := by
  apply Fin.ne_of_val_ne
  simp

private theorem descent_three_marks_card {n : ℕ} (j : Fin (n + 2)) :
    2 ≤ (Finset.univ.image (![0, 1, j] : Fin 3 → Fin (n + 2))).card := by
  exact Finset.one_lt_card.mpr ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩,
    0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, descent_mark_one_ne_zero n⟩

private theorem descent_three_marks_injective {n : ℕ} (i : Fin n) :
    Function.Injective (![0, 1, i.succ.succ] : Fin 3 → Fin (n + 2)) := by
  have h10 := descent_mark_one_ne_zero n
  have hi0 := Fin.succ_ne_zero i.succ
  have hi1 : i.succ.succ ≠ 1 := by
    apply Fin.ne_of_val_ne
    simp
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hi0, Ne.symm hi1]

private theorem descent_abs_mul_small {d c A B x y : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hc : c ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : |x| ≤ A * d) (hy : |y| ≤ B * d ^ (-(1 / 2) : ℝ)) :
    |x * y| ≤ A * B * d ^ c := by
  rw [abs_mul]
  calc
    |x| * |y| ≤ (A * d) * (B * d ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hA hd.le)
    _ = A * B * (d * d ^ (-(1 / 2) : ℝ)) := by ac_rfl
    _ = A * B * d ^ (1 + -(1 / 2) : ℝ) := by rw [Real.rpow_add hd, Real.rpow_one]
    _ = A * B * d ^ (1 / 2 : ℝ) := congrArg (fun p : ℝ => A * B * d ^ p) (by norm_num)
    _ ≤ A * B * d ^ c :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hc) (mul_nonneg hA hB)

private theorem descent_abs_shift (e x y s : ℝ) :
    |e - x + y + s| ≤ |e| + |x| + |y| + |s| :=
  calc
    |e - x + y + s| ≤ |e - x + y| + |s| := abs_add_le _ _
    _ ≤ (|e - x| + |y|) + |s| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      have h : |e - x| ≤ |e| + |x| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le e (-x)
      linarith only [h]

set_option linter.unusedVariables false in
theorem finite_rank_path_descent_source_bounds_of_inputs_v2
    (h_finite_rank_path_deficit_crude_and_weighted_bounds : ∀ (N : ℕ) (ν : ℝ) (hν : 0 < ν) (p j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 →
          let lam := flowLambda L β
          let G := flowG L β
          let ζ := zetaReal L β
          let U := cycleUnitU L β (n + 1)
          let W := fun z : Fin 6 → ℤ => (1 + ‖latticeEuclid z‖ / corrLength L β) ^ (2 * j)
          let positive := fun f : (Fin n → Finset (Fin 6 → ℤ)) → ℝ≥0∞ =>
            rootBracket L β fun ω => finLift fun S =>
              ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
                  (fun i => (A i : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω S},
                pathWeight L A.val * f A.val
          let Hsp := positive fun A =>
            ∑' x, ∑' y, ∑' z, ∑' w, ENNReal.ofReal
              (attachWeight L (A 0) x * attachWeight L (A (Fin.rev 0)) y *
                W (w - z) * vertexDeficit L β (pathUnion A) x z y w)
          let Kp := positive fun A =>
            ENNReal.ofReal (pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A)
              1 (⟨p + 2, by omega⟩ : ℕ+) / ζ ^ p)
          let θ := 2 / 7 + 8 * δ
          Hsp / ENNReal.ofReal U ≤
            ENNReal.ofReal (C * lam⁻¹ * G ^ (-(2 : ℤ)) * flowB L β ^ (n - 1)) ∧
          Kp / ENNReal.ofReal (U * ζ) ≤ ENNReal.ofReal (C * lam ^ (-1 - 2 * θ)) ∧
          ∀ i : Fin n,
            let Ap := positive fun A =>
              ENNReal.ofReal ((A i).card * normalizedVolume L β (A i) ^ p *
                pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 1)
            Ap / ENNReal.ofReal (U * ζ) ≤ ENNReal.ofReal (C * lam ^ (-1 - 2 * θ)) ∧
            max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
              (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤
              C * lam ^ (-ν))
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
    (h_normalized_scalar_path_deficit_equations : ∀ (nMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (n : ℕ) [NeZero n], n ≤ nMax →
        let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hK (b : ℝ) (r : ℕ) [NeZero r] := normalizedSecondMomentPathDeficit L b.toNNReal r
        let hA (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedMarkedPathDeficit L b.toNNReal r i
        let v := vRate L β
        let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
        let c₃ (j : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, j])
        let eH := timeDeriv L (fun b => h b n) β + a * h β n -
          (((n : ℝ) + 2) * h β (n + 1) + c₂)
        let eK := timeDeriv L (fun b => hK b n) β + (a + 1 + v) * hK β n -
          (((n : ℝ) + 2) * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) +
            c₃ 1 + (1 + v / 3) * h β n)
        DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
        DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
        cycleSum L β (n + 2) (markVector [0, 1]) < ⊤ ∧
        cycleSum L β (n + 2) (markVector [0, 1, 1]) < ⊤ ∧
        ∀ i : Fin n,
          let eA := timeDeriv L (fun b => hA b n i) β + (a + 1 + v) * hA β n i -
            (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + c₃ i.succ.succ)
          DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
          cycleSum L β (n + 2) (markVector [0, 1, i.succ.succ]) < ⊤ ∧
          |eH| + |eK| + |eA| ≤ C * flowLambda L β ^ c)
    (h_normalized_spatial_path_deficit_equation : ∀ (nMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (n : ℕ) [NeZero n], n ≤ nMax →
        let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hξ (b : ℝ) (r : ℕ) [NeZero r] := spatialPathDeficitCoeff L b.toNNReal r
        let u := uRate L β
        let eξ := timeDeriv L (fun b => hξ b n) β + (a + 1 + u) * hξ β n -
          (((n : ℝ) + 2) * hξ β (n + 1) + spatialCycleCoeff L β (n + 2) 1 +
            2 * (1 + u) * h β n)
        DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
        ContDiffAt ℝ 2 (phasedCycleSum L β (n + 2) 1) 0 ∧
        |eξ| ≤ C * flowLambda L β ^ c)
    (h_fixed_rank_scalar_cycle_laws : ∀ (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (R : ℕ) (hR : max r 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_fixed_rank_spatial_cycle_laws : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ (r : ℕ) (inst : NeZero r), 2 ≤ r → ∀ (R : ℕ) (instR : NeZero R), max r 2700 ≤ R → Even R →
    ∃ c₁ : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c₁ ce) ∧
    ∃ c₂ > (0 : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    (∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ i : Fin r, i ≠ 0 →
          |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ C * flowLambda L β ^ (c₁ ce)) ∧
    (∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let ξ := corrLength L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          Integrable (fun p => profilePsi p ^ (R - i.val + 1) *
            profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
          ‖phasedCycleSum L β R i (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) -
              (profile R i.val w : ℂ)‖ ≤ C * lam ^ c₂))
    (h_large_odd_rank_path_boundary_bound : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ d : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < d N' ce) ∧
    ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
    ∀ R : ℕ, N + 1 ≤ R → 2700 ≤ R → Even R →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let D := CM * (N : ℝ) ^ (-(3 : ℤ)) + C * flowLambda L β ^ d N ce
        normalizedPathDeficit L β N ∈ Set.Icc 0 D ∧
        normalizedSecondMomentPathDeficit L β N ∈ Set.Icc 0 D ∧
        spatialPathDeficitCoeff L β N ∈ Set.Icc 0 D ∧
        ∀ i : Fin N, normalizedMarkedPathDeficit L β N i ∈ Set.Icc 0 D)
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < c N' ce) ∧
    ∀ M : ℝ, ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce → ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem (N + 3) (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let h (b : ℝ) (n : ℕ) [NeZero n] := normalizedPathDeficit L b.toNNReal n
        let hK (b : ℝ) (n : ℕ) [NeZero n] := normalizedSecondMomentPathDeficit L b.toNNReal n
        let hA (b : ℝ) (n : ℕ) [NeZero n] (i : Fin n) :=
          normalizedMarkedPathDeficit L b.toNNReal n i
        let hξ (b : ℝ) (n : ℕ) [NeZero n] := spatialPathDeficitCoeff L b.toNNReal n
        ∀ (n : ℕ) [NeZero n], n < N →
          let next := (n : ℝ) + 2
          let k₂ := cycleConst (n + 2)
          let k₃ := threeMarkConstDoubled (n + 2)
          let σ := spatialCycleConst (n + 2) 1
          let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
          let c₃ (i : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, i])
          let eH := timeDeriv L (fun b => h b n) β + n * h β n -
            (next * h β (n + 1) + k₂)
          let eK := timeDeriv L (fun b => hK b n) β + ((n : ℝ) + 1) * hK β n -
            (next * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) + k₃ + h β n)
          let eξ := timeDeriv L (fun b => hξ b n) β + ((n : ℝ) + 1) * hξ β n -
            (next * hξ β (n + 1) + σ + 2 * h β n)
          DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
          ∀ i : Fin n,
            let eA := timeDeriv L (fun b => hA b n i) β + ((n : ℝ) + 1) * hA β n i -
              (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
                ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + threeMarkConstDistinct (n + 2))
            DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
            |eH| + |eK| + |eξ| + |eA| ≤ C * lam ^ (c N ce) ∧
            |c₂ - k₂| + |c₃ 1 - k₃| + |c₃ i.succ.succ - threeMarkConstDistinct (n + 2)| +
              |spatialCycleCoeff L β (n + 2) 1 - σ| ≤ C * lam ^ (c N ce) := by
  classical
  have _ := h_large_odd_rank_path_boundary_bound
  have rankBound (N : DescentRank) (j : Fin N.val) : max (j.val + 2) 2700 ≤ N.val + 3 :=
    max_le (by have := j.isLt; omega) (by have := N.property.1; omega)
  have scalarCycle (N : DescentRank) (j : Fin N.val) :=
    h_fixed_rank_scalar_cycle_laws (j.val + 2) inferInstance (by omega) (N.val + 3)
      (rankBound N j) (descent_top_rank_even N) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  have spatialCycle (N : DescentRank) (j : Fin N.val) :=
    h_fixed_rank_spatial_cycle_laws Cb CopAbs δ c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth (j.val + 2) inferInstance (by omega)
      (N.val + 3) inferInstance (rankBound N j) (descent_top_rank_even N)
  choose cS hcS scalarCycleAtM using scalarCycle
  choose cX hcX _ _ spatialCycleAtM using spatialCycle
  have scalarEquations (N : ℕ) :=
    h_normalized_scalar_path_deficit_equations N Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  have spatialEquation (N : ℕ) :=
    h_normalized_spatial_path_deficit_equation N Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  choose cH hcH scalarEquationsAtM using scalarEquations
  choose cξ hcξ spatialEquationAtM using spatialEquation
  -- Choose the common power before M and the late entry data.
  let exponent (N : DescentRank) (ce : ℝ) : ℝ :=
    min (1 / 2) (min (cH N.val) (min (cξ N.val)
      (Finset.univ.inf' (descent_rank_nonempty N) (fun j => min (cS N j ce) (cX N j ce)))))
  refine ⟨fun N ce => if h : 2701 ≤ N ∧ Odd N then exponent ⟨N, h⟩ ce else 1 / 2, ?_, ?_⟩
  · intro N ce hN hOdd hce
    change 0 < (if h : 2701 ≤ N ∧ Odd N then exponent ⟨N, h⟩ ce else 1 / 2)
    rw [dite_eq_left (show 2701 ≤ N ∧ Odd N from ⟨hN, hOdd⟩)]
    refine lt_min (by norm_num) (lt_min (hcH N) (lt_min (hcξ N) ((Finset.lt_inf'_iff _).mpr ?_)))
    exact fun j _ => lt_min (hcS _ j ce hce) (hcX _ j ce hce)
  intro M N _ hN hOdd
  let rank : DescentRank := ⟨N, hN, hOdd⟩
  obtain ⟨τH, hτH, scalarEquationsAt⟩ := scalarEquationsAtM N M
  obtain ⟨τξ, hτξ, spatialEquationAt⟩ := spatialEquationAtM N M
  have scalarCycleAt (j : Fin N) := scalarCycleAtM rank j M
  have spatialCycleAt (j : Fin N) := spatialCycleAtM rank j M
  choose τS hτS scalarCycleAtτ using scalarCycleAt
  choose τX hτX spatialCycleAtτ using spatialCycleAt
  let τcycles := Finset.univ.inf' (descent_rank_nonempty rank) (fun j => min (τS j) (τX j))
  refine ⟨min τH (min τξ τcycles), lt_min hτH (lt_min hτξ ?_), ?_⟩
  · exact (Finset.lt_inf'_iff _).mpr (fun j _ => lt_min (hτS j) (hτX j))
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprof ce Ce hce hCe
  have hτH' := hτe₀.trans (min_le_left τH _)
  have hτξ' := hτe₀.trans ((min_le_right τH _).trans (min_le_left τξ _))
  have hτcycle (j : Fin N) : τe ≤ min (τS j) (τX j) :=
    (hτe₀.trans ((min_le_right τH _).trans (min_le_right τξ _))).trans
      (Finset.inf'_le _ (Finset.mem_univ j))
  obtain ⟨CH, hCH, LH, hH⟩ :=
    scalarEquationsAt τe hτe hτH' Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨Cξ, hCξ, Lξ, hξ⟩ :=
    spatialEquationAt τe hτe hτξ' Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  have scalarSources (j : Fin N) :=
    scalarCycleAtτ j τe hτe ((hτcycle j).trans (min_le_left _ _)) Klook profileOrder
      rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
      Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprof ce Ce hce hCe
  have spatialSources (j : Fin N) :=
    (spatialCycleAtτ j τe hτe ((hτcycle j).trans (min_le_right _ _)) Klook profileOrder
      rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
      Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprof).1 ce Ce hce hCe
  choose CS hCS LS hS using scalarSources
  choose CX hCX LX hX using spatialSources
  obtain ⟨CB, hCB, LB, hB⟩ := h_finite_rank_path_deficit_crude_and_weighted_bounds
    N (1 / 2) (by norm_num) 0 1 le_rfl δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, _, _, _, _, _, _, LW, hW⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  let LC := Finset.univ.sup (fun j : Fin N => max (LS j) (LX j))
  let CC := Finset.univ.sup' (descent_rank_nonempty rank) (fun j => 2 * CS j + CX j)
  have hCC (j : Fin N) : 2 * CS j + CX j ≤ CC :=
    Finset.le_sup' (fun j => 2 * CS j + CX j) (Finset.mem_univ j)
  let j₀ : Fin N := ⟨0, by omega⟩
  have hCCpos : 0 < CC := lt_of_lt_of_le (by linarith only [hCS j₀, hCX j₀]) (hCC j₀)
  let A : ℝ := 10 * ((N : ℝ) + 1) + 21
  let C := CH + Cξ + CC + 7 * A * CB
  have hApos : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, max (max (max LH Lξ) (max LB LW)) (max LC (max 1 ⌈c₀⁻¹⌉₊)), ?_⟩
  intro L hL T hstanding hearly β hβ hs ht lam h hK hA hξpath n _ hn next k₂ k₃ σ c₂ c₃ eH eK eξ
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hLH, hLξ⟩, hLB, hLW⟩, hLC, hL1, hLceil⟩ := hL
  have hHist := hstanding.1
  obtain ⟨hlam, hlam₁⟩ := Auxiliary242.lambda_le_one hL1 hLceil hHist hβ hs ht
  let j : Fin N := ⟨n, hn⟩
  have hLj : max (LS j) (LX j) ≤ L :=
    (Finset.le_sup (f := fun j => max (LS j) (LX j)) (Finset.mem_univ j)).trans hLC
  let d := exponent rank ce
  have hdHalf : d ≤ 1 / 2 := min_le_left _ _
  have hdH : d ≤ cH N := (min_le_right _ _).trans (min_le_left _ _)
  have hdξ : d ≤ cξ N :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdCycle : d ≤ min (cS rank j ce) (cX rank j ce) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))))
  have lowerPower {p B : ℝ} (hB₀ : 0 ≤ B) (hp : d ≤ p) : B * lam ^ p ≤ B * lam ^ d :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hp) hB₀
  have hnMax : n ≤ N := hn.le
  obtain ⟨diffH, diffK, _, _, scalarError⟩ := hH L hLH T hstanding β hβ hs ht n hnMax
  obtain ⟨diffξ, _, spatialError⟩ := hξ L hLξ T hstanding β hβ hs ht n hnMax
  refine ⟨diffH, diffK, diffξ, ?_⟩
  intro i eA
  obtain ⟨diffA, _, scalarErrorAt⟩ := scalarError i
  refine ⟨diffA, ?_⟩
  have hCrude := (hB L hLB T hHist β hβ hs ht n (by omega)).2.2 i |>.2
  obtain ⟨⟨hBoundH, hBoundK⟩, hBoundξ, hBoundA⟩ :=
    (max_le_iff.mp hCrude).imp (max_le_iff.mp) (max_le_iff.mp)
  let sH := c₂ - k₂
  let sK := c₃ 1 - k₃
  let sξ := spatialCycleCoeff L β (n + 2) 1 - σ
  let sA := c₃ i.succ.succ - threeMarkConstDistinct (n + 2)
  -- The scalar law tests both the doubled mark and the shifted distinct mark.
  have hSources : |sH| + |sK| + |sA| + |sξ| ≤ CC * lam ^ d := by
    let mK : Fin 3 → Fin (n + 2) := ![0, 1, 1]
    let mA : Fin 3 → Fin (n + 2) := ![0, 1, i.succ.succ]
    have hKdup : ¬ Function.Injective mK :=
      fun h => (by decide : (1 : Fin 3) ≠ 2) (h (show mK 1 = mK 2 from rfl))
    have hKlist : List.ofFn mK = [0, 1, 1] := by simp [List.ofFn_succ, mK]
    have hAlist : List.ofFn mA = [0, 1, i.succ.succ] := by simp [List.ofFn_succ, mA]
    have hScalar := (hS j L ((le_max_left _ _).trans hLj) T hstanding hearly β hβ hs ht).1
      1 (descent_mark_one_ne_zero n)
    have hKbound := hScalar mK (descent_three_marks_card (1 : Fin (n + 2)))
    have hAbound := hScalar mA (descent_three_marks_card i.succ.succ)
    dsimp only at hKbound hAbound
    rw [hKlist, ite_eq_right hKdup, Real.toNNReal_coe] at hKbound
    rw [hAlist, ite_eq_left (descent_three_marks_injective i : Function.Injective mA),
      Real.toNNReal_coe] at hAbound
    have hXbound := hX j L ((le_max_right _ _).trans hLj) T hstanding hearly β hβ hs ht
      1 (descent_mark_one_ne_zero n)
    rw [Fin.val_one] at hXbound
    have hKbound' : |sH| + |sK| ≤ CS j * lam ^ d :=
      hKbound.trans (lowerPower (hCS j).le (hdCycle.trans (min_le_left _ _)))
    have hAbound' : |sH| + |sA| ≤ CS j * lam ^ d :=
      hAbound.trans (lowerPower (hCS j).le (hdCycle.trans (min_le_left _ _)))
    have hXbound' : |sξ| ≤ CX j * lam ^ d :=
      hXbound.trans (lowerPower (hCX j).le (hdCycle.trans (min_le_right _ _)))
    calc
      _ ≤ (2 * CS j + CX j) * lam ^ d := by
        linarith only [hKbound', hAbound', hXbound', abs_nonneg sH]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCC j) (Real.rpow_nonneg hlam.le _)

  constructor
  · let H := normalizedPathDeficit L β n
    let HK := normalizedSecondMomentPathDeficit L β n
    let Hξ := spatialPathDeficitCoeff L β n
    let HA := normalizedMarkedPathDeficit L β n i
    let v := vRate L β
    let u := uRate L β
    let lambdaDeriv := timeDeriv L (flowLambda L) β
    let q := ((n : ℝ) + 1) * gRate L β + lambdaDeriv / lam
    let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β + lambdaDeriv / lam
    have hRate : |gRate L β| + |v| + |u| ≤ 10 * lam :=
      ((hW L hLW T hHist).2.1 β hβ hs ht).2.1
    have hg : |gRate L β| ≤ 10 * lam := by linarith only [hRate, abs_nonneg v, abs_nonneg u]
    have hv : |v| ≤ 10 * lam := by linarith only [hRate, abs_nonneg (gRate L β), abs_nonneg u]
    have hu : |u| ≤ 10 * lam := by linarith only [hRate, abs_nonneg (gRate L β), abs_nonneg v]
    have hs₀ : 0 ≤ entryS0 L := by unfold entryS0; positivity
    have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [hs₀, hs]
    have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hβ
    have hSlope : |lambdaDeriv / lam ^ 2 + 21 / 2| ≤ δ :=
      (hHist.1.2.2.2 β β.coe_nonneg hβr hhalf ht).2.2.1
    have hlambdaDeriv : |lambdaDeriv / lam| ≤ 11 * lam := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hSlope
      have h : |lambdaDeriv / lam ^ 2| ≤ 11 :=
        abs_le.mpr ⟨by linarith only [hlo, hδ], by linarith only [hhi, hδ]⟩
      rw [show lambdaDeriv / lam = lambdaDeriv / lam ^ 2 * lam by field_simp, abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_right h hlam.le
    have hnR : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn.le
    have hq : |q| ≤ (A - 10) * lam := calc
      |q| ≤ |((n : ℝ) + 1) * gRate L β| + |lambdaDeriv / lam| := abs_add_le _ _
      _ ≤ ((N : ℝ) + 1) * (10 * lam) + 11 * lam := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
        exact add_le_add (mul_le_mul hnR hg (abs_nonneg _) (by positivity)) hlambdaDeriv
      _ = _ := by dsimp only [A]; ring
    have hqv : |q + v| ≤ A * lam :=
      (abs_add_le q v).trans ((add_le_add hq hv).trans_eq (by ring))
    have hqu : |q + u| ≤ A * lam :=
      (abs_add_le q u).trans ((add_le_add hq hu).trans_eq (by ring))
    have hTen : 10 ≤ A := by dsimp only [A]; linarith only [Nat.cast_nonneg (α := ℝ) N]
    have hq' : |q| ≤ A * lam :=
      hq.trans (mul_le_mul_of_nonneg_right (by linarith) hlam.le)
    have hu' : |u| ≤ A * lam := hu.trans (mul_le_mul_of_nonneg_right hTen hlam.le)
    have hv' : |v / 3| ≤ A * lam := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h : |v| / 3 ≤ |v| := by linarith only [abs_nonneg v]
      exact h.trans (hv.trans (mul_le_mul_of_nonneg_right hTen hlam.le))
    have smallProduct {x y : ℝ} (hx : |x| ≤ A * lam) (hy : |y| ≤ CB * lam ^ (-(1 / 2) : ℝ)) :
        |x * y| ≤ A * CB * lam ^ d :=
      descent_abs_mul_small hlam hlam₁ hdHalf hApos.le hCB.le hx hy
    have hTwice : |2 * u * H| ≤ 2 * (A * CB * lam ^ d) := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (smallProduct hu' hBoundH) (by norm_num)
    let rawH := timeDeriv L (fun b => h b n) β + a * H - (next * h β (n + 1) + c₂)
    let rawK := timeDeriv L (fun b => hK b n) β + (a + 1 + v) * HK -
      (next * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) + c₃ 1 + (1 + v / 3) * H)
    let rawξ := timeDeriv L (fun b => hξpath b n) β + (a + 1 + u) * Hξ -
      (next * hξpath β (n + 1) + spatialCycleCoeff L β (n + 2) 1 + 2 * (1 + u) * H)
    let rawA := timeDeriv L (fun b => hA b n i) β + (a + 1 + v) * HA -
      (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
        ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + c₃ i.succ.succ)
    have hRawScalar : |rawH| + |rawK| + |rawA| ≤ CH * lam ^ d := by
      apply le_trans _ (lowerPower hCH.le hdH)
      simpa only [rawH, rawK, rawA, a, H, HK, HA, next, h, hK, hA, c₂, c₃, v, lambdaDeriv,
        lam, Real.toNNReal_coe] using scalarErrorAt
    have hRawSpatial : |rawξ| ≤ Cξ * lam ^ d := by
      apply le_trans _ (lowerPower hCξ.le hdξ)
      simpa only [rawξ, a, H, Hξ, next, h, hξpath, u, lambdaDeriv, lam, Real.toNNReal_coe] using spatialError
    -- Keep the changes in the cycle terms alongside the changes in damping and forcing.
    have hShiftH : eH = rawH - q * H + 0 + sH := by
      simp only [eH, rawH, a, q, sH, H, h, Real.toNNReal_coe]
      ring
    have hShiftK : eK = rawK - (q + v) * HK + v / 3 * H + sK := by
      simp only [eK, rawK, a, q, sK, H, HK, h, hK, Real.toNNReal_coe]
      ring
    have hShiftξ : eξ = rawξ - (q + u) * Hξ + 2 * u * H + sξ := by
      simp only [eξ, rawξ, a, q, sξ, H, Hξ, h, hξpath, Real.toNNReal_coe]
      ring
    have hShiftA : eA = rawA - (q + v) * HA + 0 + sA := by
      simp only [eA, rawA, a, q, sA, HA, hA, Real.toNNReal_coe]
      ring
    have hEH := descent_abs_shift rawH (q * H) 0 sH
    have hEK := descent_abs_shift rawK ((q + v) * HK) (v / 3 * H) sK
    have hEξ := descent_abs_shift rawξ ((q + u) * Hξ) (2 * u * H) sξ
    have hEA := descent_abs_shift rawA ((q + v) * HA) 0 sA
    rw [← hShiftH, abs_zero, add_zero] at hEH
    rw [← hShiftK] at hEK
    rw [← hShiftξ] at hEξ
    rw [← hShiftA, abs_zero, add_zero] at hEA
    have hResidual : |eH| + |eK| + |eξ| + |eA| ≤ C * lam ^ d := by
      dsimp only [C]
      linarith only [hEH, hEK, hEξ, hEA, hRawScalar, hRawSpatial, hSources, hTwice,
        smallProduct hq' hBoundH, smallProduct hqv hBoundK, smallProduct hv' hBoundH,
        smallProduct hqu hBoundξ, smallProduct hqv hBoundA]
    simpa only [d, rank, dite_eq_left (show 2701 ≤ N ∧ Odd N from ⟨hN, hOdd⟩)] using hResidual
  · have hCCle : CC ≤ C := by
      have h : 0 ≤ 7 * A * CB := by positivity
      dsimp only [C]
      linarith only [hCH, hCξ, h]
    have hsources' := hSources.trans (mul_le_mul_of_nonneg_right hCCle (Real.rpow_nonneg hlam.le _))
    simpa only [sH, sK, sA, sξ, d, rank, dite_eq_left (show 2701 ≤ N ∧ Odd N from ⟨hN, hOdd⟩)]
      using hsources'

end Z6
