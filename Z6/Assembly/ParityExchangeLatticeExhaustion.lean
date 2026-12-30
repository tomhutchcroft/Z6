module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.ParityExchangeLatticeExhaustion
import Z6.Assembly.FiniteVolumeParityExchange
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Parity exchange on the lattice

The finite-volume parity identity, box truncation, and subcritical uniform integrability
supply the inputs for exhaustion on finite labelled atoms.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private theorem finite_volume_parity_exchange_input :
    ∀ (L : ℕ) (β : ℝ≥0) (V : Finset (Fin 6 → ℤ))
      (g : ContactGraph) (r : Fin g.n → Fin 6 → ℤ),
      let Tuple := Fin g.n → Finset (Fin 6 → ℤ) × Finset Bond
      let μ := percolationMeasure L β
      let event := fun (D : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (q : Tuple) (i : Fin g.n) =>
        let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
        r i ∈ D ∧ cluster σ (r i) = ((q i).1 : Set (Fin 6 → ℤ)) ∧
          ∀ e, e ∈ (q i).2 ↔ (∀ x ∈ e.1, x ∈ (q i).1) ∧ σ e = true
      let joint := fun D (q : Tuple) p => μ {ω |
        Set.InjOn (fun i => (q i).1) (g.parityClass p : Set (Fin g.n)) ∧
          ∀ i ∈ g.parityClass p, event D ω q i}
      let I := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
        (∏ i ∈ g.parityClass false, μ {ω | event D ω q i}) *
          joint (D \ g.evenUnion (fun i => (q i).1)) q true
      let J := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
        joint D q true * ∏ i ∈ g.parityClass false,
          μ {ω | event (D \ g.oddUnion (fun j => (q j).1)) ω q i}
      let tilt := fun q : Tuple => ENNReal.ofReal
        (Real.exp (-(β : ℝ) * sharedBoundary L g (fun i => (q i).1)))
      ∀ q, I V q = J V q * tilt q ∧
        ((∃ i j, g.odd i ≠ g.odd j ∧ ¬ Disjoint (q i).1 (q j).1) → I V q = 0 ∧ J V q = 0) := by
  intro L β V g r
  exact finite_volume_parity_exchange L β V g r

private theorem box_truncation_input :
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
          atTop (𝓝 0)) := by
  intro L
  exact box_truncation L

/-- Exhaust the *labelled measure* on finite cluster atoms. For a fixed finite collection the
finite-volume weights stabilize. Positive or absolutely summable test weights are then recovered
by finite partial sums. -/
theorem parity_exchange_lattice_exhaustion (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ContactGraph) (r : Fin g.n → Fin 6 → ℤ)
    (V : ℕ → Finset (Fin 6 → ℤ)) (hV : Monotone V) (hex : ∀ v, ∃ n, v ∈ V n) :
    let Tuple := Fin g.n → Finset (Fin 6 → ℤ) × Finset Bond
    let μ := percolationMeasure L β
    let event := fun (D : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (q : Tuple) (i : Fin g.n) =>
      let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
      r i ∈ D ∧ cluster σ (r i) = ((q i).1 : Set (Fin 6 → ℤ)) ∧
        ∀ e, e ∈ (q i).2 ↔ (∀ x ∈ e.1, x ∈ (q i).1) ∧ σ e = true
    let joint := fun D (q : Tuple) p => μ {ω |
      Set.InjOn (fun i => (q i).1) (g.parityClass p : Set (Fin g.n)) ∧
        ∀ i ∈ g.parityClass p, event D ω q i}
    let I := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      (∏ i ∈ g.parityClass false, μ {ω | event D ω q i}) *
        joint (D \ g.evenUnion (fun i => (q i).1)) q true
    let J := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      joint D q true * ∏ i ∈ g.parityClass false,
        μ {ω | event (D \ g.oddUnion (fun j => (q j).1)) ω q i}
    let tilt := fun q : Tuple => ENNReal.ofReal
      (Real.exp (-(β : ℝ) * sharedBoundary L g (fun i => (q i).1)))
    let mass := I Set.univ
    let tilted := fun q => J Set.univ q * tilt q
    (∀ s : Finset Tuple, ∀ᶠ n in atTop, ∀ q ∈ s,
      I (V n) q = mass q ∧ J (V n) q = J Set.univ q) ∧
    (∀ F : Tuple → ℝ≥0∞, (∑' q, F q * mass q) = ∑' q, F q * tilted q) ∧
    (∀ F : Tuple → ℂ, Summable (fun q => F q * ((mass q).toReal : ℂ)) →
      Summable (fun q => F q * ((tilted q).toReal : ℂ)) ∧
      (∑' q, F q * ((mass q).toReal : ℂ)) = ∑' q, F q * ((tilted q).toReal : ℂ)) := by
  exact parity_exchange_lattice_exhaustion_of_inputs
    finite_volume_parity_exchange_input
    box_truncation_input
    (@subcritical_uniform_integrability) L β hβ g r V hV hex

end Z6
