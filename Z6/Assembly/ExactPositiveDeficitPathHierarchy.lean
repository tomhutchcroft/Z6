module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Proofs.ExactPositiveDeficitPathHierarchy
public import Z6.Proofs.PhasedDeficitPathOuterDerivative
public import Z6.Proofs.PhasedDeficitPathInnerDerivativeAlt
public import Z6.Assembly.VolumeMarkedDeficitPathDerivatives
public import Z6.Assembly.DeficitPathGeneratorCompactSubcriticalExhaustion

/-! # Assembly of the exact positive deficit path hierarchy -/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The intensity derivative is taken within the nonnegative intensities. Exterior roots are summed
off the path. The real marked family uses the two directed scalar residuals at frequency zero and
includes both marked terms. The paper uses one-based indices along the path and zero-based indices
on cycles. -/
theorem exact_positive_deficit_path_hierarchy
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del (k : Space) (B U : Finset Site) :=
      (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
        (gx * B.card : ℝ)
    let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
      finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
        phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
    let Res (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
          (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)
    let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    (∀ k : Space, integH (Res k) ∧ integH (Ch k) ∧ integH (DD k) ∧
      HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
        ((2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
          ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
          brH (Res k) - brH (Ch k) + brH (DD k)) (Ici 0) (β : ℝ)) ∧
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    (∀ i : Fin n, Cthree i.succ.succ < ⊤ ∧ integ (EA i) ∧
      HasDerivWithinAt (fun b : ℝ => markedPathDeficit L b.toNNReal n i)
        (3 * gx * markedPathDeficit L β n i +
          ((i.val : ℝ) + 2) * markedPathDeficit L β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * markedPathDeficit L β (n + 1) i.castSucc +
          (Cthree i.succ.succ).toReal + br (EA i)) (Ici 0) (β : ℝ)) ∧
    Cthree 1 < ⊤ ∧ integ EK ∧
    HasDerivWithinAt (fun b : ℝ => secondMomentPathDeficit L b.toNNReal n)
      (3 * gx * secondMomentPathDeficit L β n +
        ((n : ℝ) + 2) * secondMomentPathDeficit L β (n + 1) +
        2 * markedPathDeficit L β (n + 1) (Fin.last n) + (Cthree 1).toReal +
        gx * ζ * (1 + vRate L β / 3) * pathDeficit L β n + br EK) (Ici 0) (β : ℝ) := by
  exact exact_positive_deficit_path_hierarchy_of_inputs
    (fun L hL β hβ n _inst k => Z6.phased_deficit_path_outer_derivative L hL β hβ n k)
    (fun L hL β hβ n _inst k => Z6.phased_deficit_path_inner_derivative L hL β hβ n k)
    (fun L hL β hβ n _inst => Z6.volume_marked_deficit_path_derivatives L hL β hβ n)
    (fun L hL bMax hMax n _inst i k =>
      Z6.deficit_path_generator_compact_subcritical_exhaustion L hL bMax hMax n i k)
    L hL β hβ n

end Z6
