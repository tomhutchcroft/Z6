module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.BackwardAveragingFourierAdjoint
public import Z6.Assembly.FutureVolumeTransport

/-! # Assembly of the Fourier adjointness of backward averaging -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The backward coefficients condition the monotone two-intensity coupling on the actual present
cluster. Each earlier subcluster receives its share of present volume. -/
theorem backward_averaging_fourier_adjoint {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0}
    (hst : βs ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βs))
    let later (A : Shape) (q : (Bond → Bool) × (Bond → Bool)) :=
      ⋃ a ∈ A.1, cluster (seedConfig A.1 q.1 q.2) a
    let Pc (f : Set Site → ℂ) (A : Shape) :=
      (chiReal L βs / (chiReal L β * A.1.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw
    (∀ A, 0 < ((percolationMeasure L β) {ω | occurs A ω}) →
      Summable (coeff βs β A) ∧ (∑' D, coeff βs β A D) = 1 ∧
      (∀ D, 0 ≤ coeff βs β A D) ∧ ∀ k : UnitAddTorus (Fin 6),
        back βs β (fun D => fourierMark k (D.1 : Set Site)) A = fourierMark k (A.1 : Set Site)) ∧
    ∀ (k : UnitAddTorus (Fin 6)) (f g : Set Site → ℂ), f ∈ clusterHilbert L βs k → g ∈ clusterHilbert L β k →
      let lhs A := (w β A : ℂ) * conj (back βs β (fun D => f (D.1 : Set Site)) A) * g (A.1 : Set Site)
      let rhs A := (w βs A : ℂ) * conj (f (A.1 : Set Site)) * Pc g A
      (∀ A, 0 < w βs A → Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • g (later A q)) seedLaw) ∧
      Summable lhs ∧ Summable rhs ∧ (∑' A, lhs A) = ∑' A, rhs A := by
  exact backward_averaging_fourier_adjoint_of_inputs
    (fun κ hκ => future_volume_transport κ hκ) hL hst hβ

end Z6
