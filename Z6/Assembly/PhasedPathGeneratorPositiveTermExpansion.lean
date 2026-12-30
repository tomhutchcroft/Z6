module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansion
public import Z6.Assembly.ExactPositiveDeficitPathHierarchy
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
public import Z6.Assembly.DeletedMeanPhasedAttachmentVolume

/-! # Assembly of the phased path generator positive term expansion -/

public section

open Classical MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

/-- The second attachment interchanges the roots and reverses the signed displacement. The domain term
uses the point-resolved difference before summing its volume labels. The linear path coefficient
uses the same Rayleigh quotient as the exact path generator. -/
theorem phased_path_generator_positive_term_expansion (L : ℕ) (hL : 1 ≤ L)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] :
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)

        (∀ f : Site → ℝ≥0,
          let f' := fun z => (f z : ℂ)
          0 ≤ (H one f').re ∧ 0 ≤ (Ch one f').re ∧ 0 ≤ (DD one f').re ∧
            0 ≤ (X one f').re ∧ 0 ≤ (Y one f').re) ∧
        ∀ k : EuclideanSpace ℝ (Fin 6),
          0 < phi L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) →
          let Hβ := fun b : ℝ => phasedPathDeficit L b.toNNReal n k
          H one (phased k) = Hβ β ∧
          DifferentiableWithinAt ℝ Hβ (Set.Ici 0) β ∧
          derivWithin Hβ (Set.Ici 0) β - (2 * G * χ : ℝ) * r k * Hβ β -
            (n + 2 : ℕ) * phasedPathDeficit L β (n + 1) k - phasedCycleSum L β (n + 2) 1 k =
              E one k := by
  exact phased_path_generator_positive_term_expansion_of_inputs
    (fun L _hL β _hβ n _inst => Z6.exact_positive_deficit_path_hierarchy L _hL β _hβ n)
    Z6.exterior_deficits_nonneg_and_domain_order
    Z6.deleted_mean_phased_attachment_volume L hL β hβ n

end Z6
