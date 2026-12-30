module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.BackwardAdditiveMarkDissipation
public import Z6.Evolution.Generator
public import Z6.Assembly.BackwardAveragingFourierAdjoint
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the backward additive mark dissipation -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The derivative at the start of backward transport is the right intensity derivative. The per-site
pair sum uses the hatted shape weight times χ divided by squared volume, then conditions the other
cluster on the first. -/
theorem backward_additive_mark_dissipation (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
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
    let ϑ := Real.exp (-h)
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    ∀ (k : UnitAddTorus (Fin 6)) (v : Shape → ℂ), (∑' A, ENNReal.ofReal (w β A) * ‖v A‖ₑ ^ 2) = 1 →
    let Kv A := ∑' C, (w β C : ℂ) * plus k A C * v C
    let transported (b : ℝ≥0) := finLift fun A => if hA : A.Nonempty then back βs b Kv ⟨A,hA⟩ else 0
    let H (projected : Bool) (b : ℝ≥0) (A : Shape) := (A.1.card : ℂ) *
      (transported b A.1 - (if projected then markProjection L b k (transported b) A.1 else 0))
    let energy (p : Bool) (b : ℝ≥0) := ∑' A, ENNReal.ofReal (w b A * chiReal L b / (A.1.card : ℝ) ^ 2) *
      ‖H p b A‖ₑ ^ 2
    ∀ (p : Bool) (b : ℝ≥0), b ∈ Set.Icc βs β →
    let pair (A B : Shape) := if A = B then 0 else
      ENNReal.ofReal (w b A * chiReal L b / (A.1.card : ℝ) ^ 2) * mergeRate L A.1 B.1 *
        percolationMeasure L b {ω | occurs A ω ∧ occurs B ω} /
        percolationMeasure L b {ω | occurs A ω}
    let union (A B : Shape) : Shape := ⟨A.1 ∪ B.1, A.2.mono Finset.subset_union_left⟩
    let gain (ab : Shape × Shape) := (pair ab.1 ab.2).toReal * (conj (H p b ab.1) * H p b ab.2).re
    let loss := ∑' ab : Shape × Shape, pair ab.1 ab.2 *
      ‖H p b (union ab.1 ab.2) - H p b ab.1 - H p b ab.2‖ₑ ^ 2
    (∀ A, 0 < w b A → Summable (fun C => (w β C : ℂ) * plus k A C * v C)) ∧
    Summable gain ∧ loss < ⊤ ∧ energy p b < ⊤ ∧
    HasDerivWithinAt (fun x : ℝ => (energy p x.toNNReal).toReal)
      ((∑' ab, gain ab) - loss.toReal / 2) (Set.Ici (βs : ℝ)) (b : ℝ) := by
  exact backward_additive_mark_dissipation_of_inputs.{0}
    (fun Λ instFintype instDecidableEq J hJ f β hβ => Z6.merger_generator_deriv J hJ f hβ)
    (fun L hL βs β hst hβ => Z6.backward_averaging_fourier_adjoint hL hst hβ)
    Z6.box_truncation
    (fun L hL β₂ hβ₂ => Z6.subcritical_uniform_integrability hL hβ₂)
    δ M c₀ K K' hc₀ hc₀₁

end Z6
