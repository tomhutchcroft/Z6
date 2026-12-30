module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustion
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- Exhaustion uses free boxes with the per-vertex bracket averaged over the box. The intensity
derivatives converge on compact subcritical intervals, with the right derivative at zero. -/
theorem deficit_path_generator_compact_subcritical_exhaustion
    (L : ℕ) (hL : 1 ≤ L) (bMax : ℝ≥0) (hMax : (bMax : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (i : Fin n) (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let box (N : ℕ) := Finset.Icc (fun _ : Fin 6 => -(N : ℤ)) (fun _ => (N : ℤ))
    let restrict (S : Finset Site) (ω : Bond → Bool) :=
      fun e : Bond => if ∀ x ∈ e.val, x ∈ S then ω e else false
    let K (S : Finset Site) (ω : Bond → Bool) (u : Site) : Set Site :=
      {x | u ∈ S ∧ x ∈ cluster (restrict S ω) u}
    let moment (p : ℕ+) (S : Finset Site) (b : ℝ) (u : Site) :=
      (∫⁻ ω, ((K S ω u).encard : ℝ≥0∞) ^ (p : ℕ) ∂percolationMeasure L b.toNNReal).toReal
    let deficit (p : ℕ+) (S : Finset Site) (b : ℝ) (u v : Site) :=
      moment 1 S b u * moment p S b v -
        (∫⁻ ω in {ω | K S ω u ≠ K S ω v},
          ((K S ω u).encard : ℝ≥0∞) * ((K S ω v).encard : ℝ≥0∞) ^ (p : ℕ)
            ∂percolationMeasure L b.toNNReal).toReal
    let phased (S : Finset Site) (b : ℝ) (u v : Site) :=
      let μ := percolationMeasure L b.toNNReal
      ∑ z ∈ S, ∑ y ∈ S, F16.latticePhase k (y - z) *
        ((μ {ω | z ∈ K S ω u} * μ {ω | y ∈ K S ω v}).toReal -
          (μ {ω | z ∈ K S ω u ∧ y ∈ K S ω v ∧ v ∉ K S ω u}).toReal : ℝ)
    let bracket {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Finset Site) (b : ℝ) (f : (Fin n → Finset Site) → E) :=
      (S.card : ℝ)⁻¹ • ∑ x ∈ S,
        ∫ ω, (((K S ω x).encard : ℝ≥0∞).toReal)⁻¹ •
          ∑' A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n (restrict S ω) (K S ω x) ∧
              ∀ j, A j ⊆ S},
            (pathWeight L A.val).toReal • f A.val ∂percolationMeasure L b.toNNReal
    let volumeTerm (m : ℕ+) (S : Finset Site) (b : ℝ) (A : Fin n → Finset Site) :=
      let D := S \ pathUnion A
      ∑ u ∈ D, ∑ v ∈ D, attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v *
        deficit m D b u v
    let H (N : ℕ) (b : ℝ) := bracket (box N) b (fun A =>
      let D := box N \ pathUnion A
      ∑ u ∈ D, ∑ v ∈ D, (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
        phased D b u v)
    let A (N : ℕ) (b : ℝ) := bracket (box N) b (fun a => ((a i).card : ℝ) * volumeTerm 1 (box N) b a)
    let K₂ (N : ℕ) (b : ℝ) := bracket (box N) b (volumeTerm 2 (box N) b)
    let converges {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (f : ℕ → ℝ → E) (g : ℝ → E) :=
      (∀ b ∈ Icc (0 : ℝ) (bMax : ℝ), DifferentiableWithinAt ℝ g (Ici 0) b ∧
        ∀ N, DifferentiableWithinAt ℝ (f N) (Ici 0) b) ∧
      TendstoUniformlyOn f g atTop (Icc (0 : ℝ) (bMax : ℝ)) ∧
      TendstoUniformlyOn (fun N b => derivWithin (f N) (Ici 0) b)
        (fun b => derivWithin g (Ici 0) b) atTop (Icc (0 : ℝ) (bMax : ℝ))
    converges H (fun b => phasedPathDeficit L b.toNNReal n k) ∧
    converges A (fun b => markedPathDeficit L b.toNNReal n i) ∧
    converges K₂ (fun b => secondMomentPathDeficit L b.toNNReal n) := by
  exact deficit_path_generator_compact_subcritical_exhaustion_of_inputs
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    L hL bMax hMax n i k

end Z6
