module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.FullAttachmentOperatorTransport
import all Z6.Proofs.FullAttachmentOperatorTransportAux
import all Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning

/-! # Full attachment operator transport, hδ version -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

open Set

open Auxiliary77 (Site Shape shift rep weight operate)
open Auxiliary121 (anchor anchor_covariant mixed squareMass kernelMass)

set_option linter.unusedVariables false in
theorem full_attachment_operator_transport_of_inputs_hd
    (h_backward_transport_mixed_kernel_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
        let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
        let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
        let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
        let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
        let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
        let coeff (s t : ℝ≥0) (A D : Shape) :=
          D.1.card / (A.1.card : ℝ) *
          ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
          ((percolationMeasure L t) {ω | occurs A ω}).toReal
        let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
        let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
          ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
        let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
        ∀ k, ((∃ c > (0 : ℝ), ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) ∨
          (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16)) →
        boundaryMass L β < ⊤ ∧ (∀ A C, 0 < w β A → 0 < w β C →
          ‖diff k A C‖ ≤ (diff 0 A C).re ∧ (diff 0 A C).re ≤ flowG L β * attachRate L β 1 C.1) ∧
          hsSq β β (diff k) ≤ ENNReal.ofReal (flowG L β ^ 4 * C * Real.exp (4 * h) *
            (Real.sqrt (d / flowG L β ^ 3) + (boundaryMass L β).toReal / flowG L β)))
    (h_backward_transport_exceptional_kernel :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
        let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
        let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
        let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
        let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
        let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
        let coeff (s t : ℝ≥0) (A D : Shape) :=
          D.1.card / (A.1.card : ℝ) *
          ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
          ((percolationMeasure L t) {ω | occurs A ω}).toReal
        let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
        let ϑ := Real.exp (-h)
        let G := flowG L β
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
        let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
          ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
        ∀ k, ((∃ c > (0 : ℝ), ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) ∨
          (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16)) →
        hsSq β β (fun A B => back βs β (fun E => mixed β k E B - plus k E B) A) ≤
          ENNReal.ofReal (C * Real.exp (4 * h) * G * d))
    (h_transported_admissible_mark_energy_estimate :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
        ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
        let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
          if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
        let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
        let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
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
        let G := flowG L β
        let N (p : Bool) (x : ℝ) := (energy p x.toNNReal).toReal / chiReal L x
        let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
          (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
        ∀ (p : Bool) (c : ℝ), 0 < c →
          (if p then ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16
           else c = 1 ∧ ∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
          (∀ b ∈ Set.Icc βs β, energy p b < ⊤ ∧
            (∀ A, 0 < w b A → ‖H false b A‖ ≤ C * G ^ (3 / 2 : ℝ) * A.1.card) ∧
            ∃ D : ℝ, HasDerivWithinAt (N p) (D * flowG L b * chiReal L b) (Set.Ici (βs : ℝ)) b ∧
              D + N p b / 2 ≤ C / c * G ^ 3 * (boundaryMass L b).toReal) ∧
          N p βs ≤ C ^ 2 * G ^ 4 ∧ IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
          N p β / G ^ 4 ≤ C ^ 2 * Real.exp (-h / 2) + C / (c * G) * ∫ b in (βs : ℝ)..(β : ℝ), J b)
    (h_mixed_contact_translation_kernel_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (βs β : ℝ≥0) (hst : βs < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
          open Classical in
          let Site := Fin 6 → ℤ
          let Shape := {A : Finset Site // A.Nonempty}
          let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
          let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
            mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
          let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
            ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
          let rate (b : ℝ≥0) (A : Shape) := (attachMoment L b A.1 1).toReal / (chiReal L b * A.1.card)
          ∀ k : UnitAddTorus (Fin 6), (∀ A C : Shape, Summable (term β k A C) ∧
            ‖mixed β k A C‖ ≤ (mixed β 0 A C).re ∧
            (mixed β 0 A C).re ≤ min (rate β A) (rate β C)) ∧
          ∀ f ∈ clusterHilbert L β k, ∀ A : Shape,
            let row (C : Finset Site) := if h : C.Nonempty then mixed β k A ⟨C,h⟩ * f C else 0
            Integrable (fun q => finLift row q.1) (rootedLaw L β) ∧
            volumeBiasedComplex L β (fun _ C => finLift row C) =
              (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f (A.1 : Set Site))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
    let G := flowG L β
    let err₀ := C * Real.exp (-h / 2) +
      C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
    let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
    IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
    (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
    ∀ k, (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
      op β k (B β) ^ 2 ≤ ENNReal.ofReal (err₀ + C / G * integral) := by
  classical
  obtain ⟨C₁, hC₁, L₁, H₁⟩ := h_backward_transport_mixed_kernel_comparison δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₂, hC₂, L₂, H₂⟩ := h_backward_transport_exceptional_kernel δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₃, hC₃, L₃, H₃⟩ := h_transported_admissible_mark_energy_estimate δ M c₀ K K' hδ hc₀ hc₀₁
  let C := 3 * (1 + C₁ + C₂ + C₃ + C₃ ^ 2)
  refine ⟨C, by dsimp [C]; positivity, max 1 (max L₁ (max L₂ L₃)), ?_⟩
  intro L hL T hHistory βs β hlt hβ ht₀ ht h d hwindow Mark size op B J G err₀ integral
  have hL' : max L₁ (max L₂ L₃) ≤ L := (le_max_right _ _).trans hL
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans hL'
  have hL₂ : L₂ ≤ L := (le_max_left L₂ L₃).trans ((le_max_right L₁ _).trans hL')
  have hL₃ : L₃ ≤ L := (le_max_right L₂ L₃).trans ((le_max_right L₁ _).trans hL')
  have hLpos : 1 ≤ L := (le_max_left _ _).trans hL
  have hG : 0 < G := Auxiliary243.flowG_pos hLpos hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hbdy := fun b (hb : b ∈ Set.Icc βs β) =>
    (Auxiliary121.boundary_mass_le hLpos ((ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ)).trans_lt
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hJ : IntervalIntegrable J volume (βs : ℝ) β := Auxiliary121.boundary_clock_integrable hLpos hlt.le hβ
  refine ⟨hJ, hbdy, ?_⟩
  intro k hk
  let w := weight L β anchor
  have hw (A : Shape) : 0 ≤ w A := ENNReal.toReal_nonneg
  have hwt := Auxiliary77.weight_hasSum hβ anchor
  let a := Real.exp (-h / 2)
  let e := Real.exp (4 * h)
  let x := d / G ^ 3
  let r := Real.sqrt x + (boundaryMass L β).toReal / G
  have hx : 0 ≤ x := div_nonneg (Auxiliary274.flowLambda_nonneg L β hχ) (by positivity)
  have hr : 0 ≤ r := add_nonneg (Real.sqrt_nonneg _) (div_nonneg ENNReal.toReal_nonneg hG.le)
  have ha : 0 < a := Real.exp_pos _
  have he : 0 < e := Real.exp_pos _
  have hI : 0 ≤ integral := by
    apply intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hlt.le)
    intro b hb
    have hb' := (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ'
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
      (flowG_nonneg hb')) (chiReal_pos hb').le
  -- When the scalar error is large, the window bound already controls the endpoint.
  by_cases hx₁ : 1 < x
  · have hh : 0 ≤ h := sub_nonneg.mpr (Auxiliary269.flowTime_mono_real βs.coe_nonneg
      (NNReal.coe_le_coe.mpr hlt.le) hβ')
    have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
    have hr1 : 1 ≤ r := (by simpa using Real.sqrt_le_sqrt hx₁.le : 1 ≤ Real.sqrt x).trans
      (le_add_of_nonneg_right (div_nonneg ENNReal.toReal_nonneg hG.le))
    have hmain : 1 ≤ err₀ + C / G * integral := by
      change 1 ≤ C * a + C * e * r + C / G * integral
      have hC : 1 ≤ C := by dsimp [C]; nlinarith
      have hCe : 1 ≤ C * e * r := by
        simpa only [one_mul] using mul_le_mul (mul_le_mul hC he1 zero_le_one (by linarith))
          hr1 zero_le_one (mul_nonneg (by linarith) he.le)
      nlinarith [mul_nonneg (by linarith : 0 ≤ C) ha.le,
        mul_nonneg (div_nonneg (by linarith : 0 ≤ C) hG.le) hI]
    refine (pow_le_pow_left' (hk β ⟨hlt.le, le_rfl⟩) 2).trans ?_
    exact (pow_le_one₀ (n := 2) (bot_le : 0 ≤ (1 / 16 : ℝ≥0∞)) (by norm_num)).trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hmain)
  have hxs : x ≤ Real.sqrt x := by
    have hs := Real.sqrt_le_sqrt (le_of_not_gt hx₁)
    rw [Real.sqrt_one] at hs
    nlinarith [Real.sq_sqrt hx, mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs)]
  have hmix := (h_mixed_contact_translation_kernel_bound L hLpos βs β hlt hβ k).2
  have h₁ := (H₁ L hL₁ T hHistory βs β hlt hβ ht₀ ht hwindow anchor anchor_covariant k (Or.inr hk)).2.2
  have h₂ := H₂ L hL₂ T hHistory βs β hlt hβ ht₀ ht hwindow anchor anchor_covariant k (Or.inr hk)
  have h₃ := H₃ L hL₃ T hHistory βs β hlt hβ ht₀ ht hwindow anchor anchor_covariant k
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
  let Q := mixed L β k
  let P := plus k
  let u₁ A C := back βs β (fun D => Q D C) A - Q A C
  let u₂ A C := back βs β (fun D => Q D C - P D C) A
  let S (v : Shape → ℂ) (A : Shape) := back βs β (operate w P v) A
  let r₁ := C₁ * e * r
  let r₂ := C₂ * e * x
  let r₃ := C₃ ^ 2 * a + C₃ / G * integral
  have hr₁ : 0 ≤ r₁ := mul_nonneg (mul_nonneg hC₁.le he.le) hr
  have hr₂ : 0 ≤ r₂ := mul_nonneg (mul_nonneg hC₂.le he.le) hx
  have hr₃ : 0 ≤ r₃ := add_nonneg (mul_nonneg (sq_nonneg _) ha.le)
    (mul_nonneg (div_nonneg hC₃.le hG.le) hI)
  have hK₁ : kernelMass w u₁ ≤ ENNReal.ofReal (G ^ 4 * r₁) := by
    rw [Auxiliary121.kernelMass_eq hw]
    exact h₁.trans_eq (congrArg ENNReal.ofReal (by dsimp [r₁, e, r, x]; ring))
  have hK₂ : kernelMass w u₂ ≤ ENNReal.ofReal (G ^ 4 * r₂) := by
    rw [Auxiliary121.kernelMass_eq hw]
    exact h₂.trans_eq (congrArg ENNReal.ofReal (by dsimp [r₂, e, x]; field_simp; ring))
  have hQ : ∀ A C, ‖Q A C‖ ≤ 1 := Auxiliary121.mixed_le_one hLpos hβ hG k
  have hP : ∀ A C, ‖P A C‖ ≤ 1 := by
    apply Auxiliary121.plus_le_one hLpos hβ
    · intro A C
      unfold plusContact
      split_ifs
      · exact tsum_nonneg fun _ => tsum_nonneg fun _ => mul_nonneg
          (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg) (Auxiliary257.attachWeight_nonneg ..)
      · exact le_rfl
    · intro A C z
      exact Auxiliary121.contact_bound hlt.le (fun A C u v => {p | good A C u v p})
        (fun A C _ _ p hp => by
          obtain ⟨B, E, hu, hv, hl, _, _, hp⟩ := hp
          exact Auxiliary121.connection_of_live_path (A.1 ∪ C.1) p (fun _ h => h.1) hl hp hu hv)
        (fun A C => D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2) A C z
  let support (A : Shape) : Finset Shape := A.1.powerset.preimage Subtype.val Subtype.val_injective.injOn
  have hcoeff (A D : Shape) (hD : D ∉ support A) : coeff βs β A D = 0 := by
    have hn : ¬ D.1 ⊆ A.1 := by simpa [support, Finset.mem_powerset] using hD
    have hz : {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1} = ∅ := by
      ext q
      exact ⟨fun h => (hn h.2.2).elim, False.elim⟩
    simp only [coeff, hz, measure_empty, ENNReal.toReal_zero, mul_zero, zero_div]
  -- Apply the dissipation estimate to a unit vector and add the two kernel errors.
  have hunit (v : Shape → ℂ) (hv : squareMass w v = 1) :
      squareMass w (operate w Q v) ≤ ENNReal.ofReal (G ^ 4 * (3 * (r₃ + r₂ + r₁))) := by
    have hvt : squareMass w v ≠ ⊤ := by simp [hv]
    have hsv := (Auxiliary121.weighted_square_eq hw hvt).1
    obtain ⟨hfinite, _, _, henergy⟩ := h₃ v hv false 1 one_pos ⟨rfl, hk⟩
    have hE := (hfinite β ⟨hlt.le, le_rfl⟩).1
    have hne (A : Shape) : A.1.Nonempty := A.2
    simp only [Bool.false_eq_true, ite_false, sub_zero, finLift_coe, dite_eq_left (hne _),
      Real.toNNReal_coe, one_mul] at hE henergy
    let energy := ∑' A : Shape, ENNReal.ofReal (w A * chiReal L β / (A.1.card : ℝ) ^ 2) *
      ‖(A.1.card : ℂ) * S v A‖ₑ ^ 2
    change energy < ⊤ at hE
    change energy.toReal / chiReal L β / G ^ 4 ≤ r₃ at henergy
    have heq : energy = ENNReal.ofReal (chiReal L β) * squareMass w (S v) :=
      Auxiliary121.energy_eq hχ w hw (S v)
    rw [heq] at hE henergy
    have hSfin : squareMass w (S v) ≠ ⊤ := fun htop =>
      hE.ne (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hχ).ne'])
    have hSreal : (squareMass w (S v)).toReal ≤ G ^ 4 * r₃ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hχ.le, mul_div_cancel_left₀ _ hχ.ne'] at henergy
      exact (div_le_iff₀ (pow_pos hG 4)).mp henergy |>.trans_eq (mul_comm _ _)
    have hS : squareMass w (S v) ≤ ENNReal.ofReal (G ^ 4 * r₃) := by
      simpa only [ENNReal.ofReal_toReal hSfin] using ENNReal.ofReal_le_ofReal hSreal
    have hed := fun A => Auxiliary121.back_decompose hw hwt hsv hQ hP (coeff βs β) support hcoeff A
    rw [show operate w Q v = (fun A => S v A + operate w u₂ v A - operate w u₁ v A) from funext hed]
    have he₁ := (Auxiliary121.hs_bound hw hv.le (hK₁.trans_lt ENNReal.ofReal_lt_top).ne).trans hK₁
    have he₂ := (Auxiliary121.hs_bound hw hv.le (hK₂.trans_lt ENNReal.ofReal_lt_top).ne).trans hK₂
    refine (Auxiliary121.squareMass_sub_add w _ _ _).trans ((mul_le_mul' le_rfl
      (add_le_add (add_le_add hS he₂) he₁)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hr₃) (mul_nonneg (by positivity) hr₂),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by positivity) hr₃) (mul_nonneg (by positivity) hr₂))
        (mul_nonneg (by positivity) hr₁),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hscalar : 3 * (r₃ + r₂ + r₁) ≤ err₀ + C / G * integral := by
    have hC₁₂ : 3 * (C₁ + C₂) ≤ C := by dsimp [C]; nlinarith
    have hC₃₃ : 3 * C₃ ^ 2 ≤ C := by dsimp [C]; nlinarith
    have hC₃' : 3 * C₃ ≤ C := by dsimp [C]; nlinarith
    have hxr : x ≤ r := hxs.trans (le_add_of_nonneg_right (div_nonneg ENNReal.toReal_nonneg hG.le))
    have h₂' : r₂ ≤ C₂ * e * r := mul_le_mul_of_nonneg_left hxr (mul_nonneg hC₂.le he.le)
    change _ ≤ C * a + C * e * r + C / G * integral
    calc
      _ ≤ 3 * (r₃ + C₂ * e * r + r₁) := by gcongr
      _ = (3 * C₃ ^ 2) * a + (3 * (C₁ + C₂)) * (e * r) + (3 * C₃) / G * integral := by
        simp only [r₃, r₁, div_eq_mul_inv]
        ring
      _ ≤ _ := by
        rw [mul_assoc C e r]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₃₃ ha.le)
          (mul_le_mul_of_nonneg_right hC₁₂ (mul_nonneg he.le hr)))
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₃' hG.le) hI)
  let E := ENNReal.ofReal (err₀ + C / G * integral)
  suffices hop : op β k (B β) ≤ E ^ (1 / 2 : ℝ) by
    exact (pow_le_pow_left' hop 2).trans_eq (by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num [E])
  refine iSup_le fun f => iSup_le fun hf => ENNReal.rpow_le_rpow ?_ (by norm_num)
  let v (A : Shape) := f.1 A.1
  have hv : squareMass w v ≤ 1 := by
    rw [squareMass, Auxiliary121.square_sum hβ f.1 (fun A => by
      rw [rep, Auxiliary121.eval_shift f.2.1, norm_mul, Auxiliary77.phase_norm, one_mul])]
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
      (by simpa only [ENNReal.one_rpow] using hf)
  have hsv := (Auxiliary121.weighted_square_eq hw (hv.trans_lt ENNReal.one_lt_top).ne).1
  have hop := Auxiliary121.mixed_action hLpos hβ hG f.2.1 hsv
    (fun A => (hmix f.1 f.2 A).2)
  have hmass := Auxiliary121.unit_bound hw hunit v hv
  have hB : squareMass w (fun A => (G ^ 2 : ℂ) * B β f.1 A.1) =
      ENNReal.ofReal (G ^ 4) * volumeBiased L β (fun A => ‖B β f.1 A‖ₑ ^ 2) := by
    rw [Auxiliary121.squareMass_smul, squareMass, Auxiliary121.square_sum hβ _ (fun A =>
      Auxiliary121.op_norm_invariant hG hop A (-anchor A))]
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hG.le]
    rw [← ENNReal.ofReal_pow (sq_nonneg G), ← pow_mul]
  rw [show operate w Q v = (fun A => (G ^ 2 : ℂ) * B β f.1 A.1) from funext hop, hB] at hmass
  have h₄ : ENNReal.ofReal (G ^ 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hG 4)).ne'
  have hfin : ENNReal.ofReal (G ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprod := hmass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscalar (by positivity)))
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ G ^ 4)] at hprod
  have hc := mul_le_mul' (le_refl ((ENNReal.ofReal (G ^ 4))⁻¹)) hprod
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel h₄ hfin, one_mul] using hc

end Z6
