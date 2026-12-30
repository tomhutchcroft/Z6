module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Proofs.MixedAttachmentKernelDecomposition
public import Z6.Proofs.AdmissibleKernelSchurBoundsAlt
public import Z6.Assembly.ExceptionalMixedKernelHilbertSchmidt
public import Z6.Assembly.MixedContactMassIncrement

/-! # Assembly of the mixed attachment kernel decomposition -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem mixed_attachment_kernel_decomposition (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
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
    let minus k (A B : Shape) := mixed β k A B - plus k A B
    let nrm (b : ℝ≥0) (f : Shape →₀ ℂ) := Real.sqrt (f.sum fun A z => w b A * ‖z‖ ^ 2)
    let op (s t : ℝ≥0) (J : Shape → Shape → ℂ) : ℝ≥0∞ := ⨆ f : Shape →₀ ℂ, ⨆ g : Shape →₀ ℂ,
      ‖f.sum (fun A z => g.sum fun B y => (w s A * w t B : ℝ) • (conj z * J A B * y))‖ₑ /
        ENNReal.ofReal (nrm s f * nrm t g)
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
    (∀ k, (∀ A B, mixed β k A B = plus k A B + minus k A B ∧
             ‖plus k A B‖ ≤ (plus 0 A B).re ∧ ‖minus k A B‖ ≤ (minus 0 A B).re) ∧
       op βs β (plus k) ≤ ENNReal.ofReal (C * flowG L β ^ 2) ∧
       (∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖plus k A B‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * flowG L β ^ (3 / 2 : ℝ)) ^ 2)) ∧
       hsSq βs β (minus k) ≤ ENNReal.ofReal (C * Real.exp (4 * h) * flowG L β * d)) ∧
    let G := flowG L β
    S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
    max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
      C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
        d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)) := by
  exact mixed_attachment_kernel_decomposition_of_inputs
    Z6.admissible_kernel_schur_bounds Z6.exceptional_mixed_kernel_hilbert_schmidt
    Z6.mixed_contact_mass_increment δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
