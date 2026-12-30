module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PathSwitchingCollapseIdentity
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.PathContactPivotalSubsetBijection

/-! # Assembly of the path switching collapse identity -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

private theorem switchingPremise
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ := by
  exact switching_lemma (L := L) (β := β) hL hβ₀ hβ

private theorem pivotalBijectionPremise
    (η : Bond → Bool) (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ)
    (hF : cluster η b = (F : Set (Fin 6 → ℤ))) (hc : c ∈ F) (d : ℕ) :
    let Site := Fin 6 → ℤ
    let split (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond) :=
      let σ := fun e => if e ∈ E then false else η e
      pathUnion A = F ∧ Function.Injective A ∧
      (∀ j, (A j : Set Site) ∈ clusters σ) ∧ b ∈ A 0 ∧ c ∈ A (Fin.last d) ∧
      E = Finset.univ.image edge ∧ Function.Injective edge ∧
      ∀ j : Fin d, η (edge j) = true ∧
        ∃ x ∈ A j.castSucc, ∃ y ∈ A j.succ, (edge j).val = s(x, y)
    (∀ (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond), split E A edge →
      E.card = d ∧ (E : Set Bond) ⊆ pivotalBonds η b c) ∧
    ∀ E : Finset Bond, E.card = d → (E : Set Bond) ⊆ pivotalBonds η b c →
      ∃! p : (Fin (d + 1) → Finset Site) × (Fin d → Bond), split E p.1 p.2 := by
  exact path_contact_pivotal_subset_bijection η F b c hF hc d

/-- The rooted per-site bracket uses jointly translation-invariant exterior tests. The switching
factor is used at positive intensity. Nonnegative tests give the measure identity and the
volume-mark domination, and an integrable complex test gives the same equality. -/
theorem path_switching_collapse_identity
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let shift (x : Site) (e : Bond) : Bond :=
      ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
    let exteriorTest {E : Type} [MeasurableSpace E]
        (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
      (∀ F b c, Measurable (ψ F b c)) ∧
      (∀ F b c (ω : Bond → Bool) x,
        ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
    let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
        (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
      rootBracket L β (fun ω K =>
        ∑' A : {A : Fin n → Finset Site //
            (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
          let F := pathUnion A.val
          pathWeight L A.val * mark A.val *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
    let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
        (mark : Finset Site → ℝ≥0∞) :=
      rootBracket L β (fun ω K =>
        finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
    let switch := switchingFactor L β
    (∀ ψ, exteriorTest ψ →
      left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
      ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
        ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
    ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
      let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
      right absTest (fun _ => 1) < ⊤ →
      let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
        ∑' A : {A : Fin n → Finset Site //
            (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
          let F := pathUnion A.val
          (pathWeight L A.val).toReal *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
      let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
        finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
      left absTest (fun _ => 1) < ⊤ ∧
      Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs := by
  exact path_switching_collapse_identity_of_inputs switchingPremise pivotalBijectionPremise
    L hL β hβ₀ hβ n

end Z6
