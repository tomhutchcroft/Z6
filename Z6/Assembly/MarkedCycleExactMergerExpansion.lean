module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MarkedCycleExactMergerExpansion
import Z6.Evolution.Generator
import Z6.Assembly.MomentGenerator
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ExteriorDeletionLossNonneg

/-! Exact merger expansion of marked cycles. -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

universe u

namespace Z6

private theorem mergerGeneratorInput :
    ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
    (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β :=
  fun Λ instF instD J hJ f β hβ => @merger_generator_deriv.{u} Λ instF instD J hJ f β hβ

private theorem boxTruncationInput :
    ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)) :=
  box_truncation

private theorem exteriorDeletionLossInput :
    ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (_hAC : Disjoint A C) (m : ℕ) (_hm : 1 ≤ m),
    let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
    let Lm := ℓ.toReal / normalizer
    let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
    (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
    ℓ < ⊤ ∧
    Summable (fun x => attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
    ℓ.toReal = ∑' x, attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
    0 ≤ ℓ.toReal ∧
    mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
    (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal) :=
  fun _L hL _β hβ A C hAC m hm => exterior_deletion_loss_nonneg hL hβ A C hAC m hm

/-- The finite merger calculation is exhausted to the lattice, where the attachment coefficients have
the stated means. The split sum chooses the subset of labels put on the right half at each
position. Multiplicities are counted before any equal marked rank terms are collected. -/
theorem marked_cycle_exact_merger_expansion :
    let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      (cycleSum L β r a).toReal
    let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
        (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
      ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
        (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
        (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
          (∏ j, ((A.val j).card : ℝ) ^ a j) *
          (flowG L β * chiReal L β *
            (∑ j,
              ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
              if a j = 2 then
                zetaReal L β / (A.val j).card *
                  contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
              else 0)) -
            ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
    let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      rootBracketReal L β (remainderWeight L β r a)
    let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
      ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        C L β (r + 1) (markVector (List.ofFn fun v =>
          if m v < j then (m v).castSucc
          else if j < m v then (m v).succ
          else if v ∈ S then j.succ else j.castSucc))
    let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      if ∃ j, a j = 2 then
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
          C L β r (fun j => if 0 < a j then 1 else 0)
      else 0
    let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      Integrable (fun ω =>
        remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β)
    (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      ∀ (r : ℕ) [NeZero r], 2 ≤ r →
      (∀ i : Fin r, i ≠ 0 →
        let a := markVector [0, i]
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (2 * flowG L β * chiReal L β * C L β r a +
            ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
            ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
            E L β r a) (Ici 0) (β : ℝ)) ∧
      (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        let a := markVector (List.ofFn m)
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (3 * flowG L β * chiReal L β * C L β r a +
            splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))) := by
  exact marked_cycle_exact_merger_expansion_of_inputs.{0}
    mergerGeneratorInput
    @moment_generator
    boxTruncationInput
    @subcritical_uniform_integrability
    @marked_attachment_means
    @cluster_conditioning_indep
    exteriorDeletionLossInput

end Z6
