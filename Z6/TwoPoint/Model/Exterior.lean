module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Library

/-!
# Two independent fields
-/

public section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Model

theorem closeAt_or (B : Finset Pt) (ω η : Config) :
    closeAt B (fun e => ω e || η e) = fun e => closeAt B ω e || closeAt B η e := by
  funext e
  simp only [closeAt]
  split_ifs <;> simp

theorem measurable_or : Measurable fun q : Config × Config => fun e => q.1 e || q.2 e := by
  refine measurable_pi_iff.2 fun e => ?_
  have h1 : Measurable fun q : Config × Config => (q.1 e, q.2 e) :=
    ((measurable_pi_apply e).comp measurable_fst).prodMk
      ((measurable_pi_apply e).comp measurable_snd)
  exact (measurable_of_countable (fun p : Bool × Bool => p.1 || p.2)).comp h1

/-- The exterior conditioning of the library with empty deletion. -/
theorem condition_one (L : ℕ) (β : ℝ≥0) (B : Finset Pt) {P : Set Config}
    (hP : MeasurableSet P) (hp : Incident B P) (F : Config → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, (if ω ∈ P then F (closeAt B ω) else 0) ∂percolationMeasure L β) =
      percolationMeasure L β P * ∫⁻ ω, F (closeAt B ω) ∂percolationMeasure L β := by
  have h := condition_exterior L β ∅ B hP (fun ω ω' h => hp ω ω' h) F hF
  simp only [Finset.empty_union] at h
  rw [← h, ← lintegral_indicator hP]
  exact lintegral_congr fun ω => by simp only [Set.indicator_apply]

/-- Source: `tp:outside`. -/
theorem exteriorProduct_aux (L : ℕ) (β γ : ℝ≥0) (hle : β ≤ γ) (B : Finset Pt)
    (P Q : Set Config) (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hp : Incident B P) (hq : Incident B Q) (F : Config → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q : Config × Config,
        (if q.1 ∈ P ∧ q.2 ∈ Q then F (closeAt B (fun e => q.1 e || q.2 e)) else 0)
          ∂((percolationMeasure L β).prod (percolationMeasure L (γ - β)))) =
      percolationMeasure L β P * percolationMeasure L (γ - β) Q *
        ∫⁻ ω, F (closeAt B ω) ∂percolationMeasure L γ := by
  have hG : Measurable fun q : Config × Config => F (closeAt B (fun e => q.1 e || q.2 e)) :=
    hF.comp ((measurable_closeAt B).comp measurable_or)
  have hI : Measurable fun q : Config × Config =>
      (if q.1 ∈ P ∧ q.2 ∈ Q then F (closeAt B (fun e => q.1 e || q.2 e)) else 0) :=
    Measurable.ite ((measurable_fst hP).inter (measurable_snd hQ)) hG measurable_const
  have hmix (η : Config) : Measurable fun z : Config => fun e => z e || closeAt B η e :=
    measurable_or.comp (measurable_id.prodMk measurable_const)
  have hmix' (ω : Config) : Measurable fun z : Config => fun e => closeAt B ω e || z e :=
    measurable_or.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod_symm _ hI.aemeasurable]
  have h1 (η : Config) :
      (∫⁻ ω, (if ω ∈ P ∧ η ∈ Q then F (closeAt B (fun e => ω e || η e)) else 0)
        ∂percolationMeasure L β) = percolationMeasure L β P *
        (if η ∈ Q then ∫⁻ ω, F (closeAt B (fun e => ω e || η e)) ∂percolationMeasure L β
          else 0) := by
    by_cases hη : η ∈ Q
    · simp only [hη, and_true, ite_true, closeAt_or]
      exact condition_one L β B hP hp (fun z => F (fun e => z e || closeAt B η e))
        (hF.comp (hmix η))
    · simp [hη]
  simp_rw [h1]
  have hsec : Measurable fun η : Config =>
      ∫⁻ ω, F (closeAt B (fun e => ω e || η e)) ∂percolationMeasure L β :=
    hG.lintegral_prod_left'
  have hsec' : Measurable fun η : Config => (if η ∈ Q then
      ∫⁻ ω, F (closeAt B (fun e => ω e || η e)) ∂percolationMeasure L β else 0) :=
    Measurable.ite hQ hsec measurable_const
  rw [lintegral_const_mul _ hsec', mul_assoc]
  congr 1
  have h2 : (∫⁻ η, (if η ∈ Q then
        ∫⁻ ω, F (closeAt B (fun e => ω e || η e)) ∂percolationMeasure L β else 0)
        ∂percolationMeasure L (γ - β)) =
      ∫⁻ η, ∫⁻ ω, (if η ∈ Q then F (closeAt B (fun e => ω e || η e)) else 0)
        ∂percolationMeasure L β ∂percolationMeasure L (γ - β) :=
    lintegral_congr fun η => by split_ifs <;> simp
  rw [h2, lintegral_lintegral_swap (Measurable.ite (measurable_fst hQ)
    (hG.comp measurable_swap) measurable_const).aemeasurable]
  have h3 (ω : Config) : (∫⁻ η, (if η ∈ Q then F (closeAt B (fun e => ω e || η e)) else 0)
        ∂percolationMeasure L (γ - β)) = percolationMeasure L (γ - β) Q *
        ∫⁻ η, F (closeAt B (fun e => ω e || η e)) ∂percolationMeasure L (γ - β) := by
    simp only [closeAt_or]
    exact condition_one L (γ - β) B hQ hq (fun z => F (fun e => closeAt B ω e || z e))
      (hF.comp (hmix' ω))
  simp_rw [h3]
  rw [lintegral_const_mul _ hG.lintegral_prod_right']
  congr 1
  rw [← lintegral_prod _ hG.aemeasurable, ← superposition_law L β γ hle,
    lintegral_map (f := fun ω => F (closeAt B ω)) (hF.comp (measurable_closeAt B)) measurable_or]

end Z6.TwoPoint.Model
end
