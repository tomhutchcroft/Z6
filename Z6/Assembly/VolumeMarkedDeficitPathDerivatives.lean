module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.VolumeMarkedPathFiniteness
public import Z6.Proofs.VolumeMarkedPathMarkedDerivative
public import Z6.Proofs.VolumeMarkedPathSecondDerivative

/-! # Volume-marked deficit path derivatives -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- The marked position i is counted from zero in Lean. The paper's two multiplicities therefore
become i.val + 2 and n - i.val + 1. The last position of the appended marked path is Fin.last n. -/
theorem volume_marked_deficit_path_derivatives
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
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
  exact ⟨fun i =>
    ⟨volume_marked_deficit_path_derivatives_c1_1 L hL β hβ n i,
     volume_marked_deficit_path_derivatives_c1_2 L hL β hβ n i,
     volume_marked_deficit_path_derivatives_c1_3 L hL β hβ n i⟩,
    volume_marked_deficit_path_derivatives_c2 L hL β hβ n,
    volume_marked_deficit_path_derivatives_c3 L hL β hβ n,
    volume_marked_deficit_path_derivatives_c4 L hL β hβ n⟩

end Z6
