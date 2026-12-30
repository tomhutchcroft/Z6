module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Proofs.ProjectedAttachmentOperatorTransport
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.FutureVolumeSemigroupMeanAux
import all Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.StoppedReciprocalCoupling
import all Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Defs.Sec5
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ProjectedAttachmentOperatorTransportAux

/-! Projected attachment operator transport with the hδ hypothesis. -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary77 (Site Shape shift weight rep operate)
open Auxiliary120

set_option linter.unusedVariables false in
theorem projected_attachment_operator_transport_of_inputs_hd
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
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
    let G := flowG L β
    let err₀ := C * Real.exp (-h / 2) +
      C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
    let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
    IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
    (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
    ∀ k (c : ℝ), 0 < c →
      (∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) →
      op β k (left β k) ^ 2 ≤ ENNReal.ofReal (err₀ + C / (c * G) * integral) := by
  obtain ⟨C₁, hC₁, L₁, h₁⟩ :=
    h_backward_transport_mixed_kernel_comparison δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₂, hC₂, L₂, h₂⟩ :=
    h_backward_transport_exceptional_kernel δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₃, hC₃, L₃, h₃⟩ :=
    h_transported_admissible_mark_energy_estimate δ M c₀ K K' hδ hc₀ hc₀₁
  clear h_backward_transport_mixed_kernel_comparison h_backward_transport_exceptional_kernel
    h_transported_admissible_mark_energy_estimate
  obtain ⟨a, ha, Lg, hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lr, hr⟩ := stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (max 11 (-Real.log c₀)))
  let D := 1 + (a^3)⁻¹
  let C := 16 * (C₁ + C₂ * D + C₃^2 + C₃) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, max (max (max L₁ L₂) L₃) (max (max Lg Lr) (max 1 N)), ?_⟩
  intro L hL T history βs β hst hβ ht₀ ht h d hwin Mark size op B perp left both J G err₀ integral
  have hL₁ : 1 ≤ L := by omega
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L :=
    by simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hG : 0 < G := Auxiliary243.flowG_pos hL₁ hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβR
  obtain ⟨b₀, hhalf, hb₀, htime₀⟩ := Auxiliary269.exists_entry_time hL₁ hβ ht₀
  let e := b₀.toNNReal
  have heq : (e : ℝ) = b₀ := Real.coe_toNNReal _ (by linarith)
  have he : (e : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal, heq]
    exact (ENNReal.ofReal_le_ofReal hb₀).trans_lt hβR
  have he₀ : flowTime L e = entryS0 L := by rwa [heq]
  have hehalf : (1 / 2 : ℝ) ≤ e := by rwa [heq]
  have het : e ≤ β := NNReal.coe_le_coe.mp (by rwa [heq])
  have hrec := (hr L (by omega) T history e he he₀ β hβ ht₀ ht).2
  have hspos := window_left_pos (s := βs) hL₁ hc₀ hc₀₁ history he he₀ hehalf het hβ ht₀ hrec
    (hN L (by omega)) hwin
  have hlow : a * d ^ (0.287 : ℝ) ≤ G := (hg L (by omega) T history e he he₀ β hβ ht₀ ht).2.2
  have hd : 0 < d := flowLambda_pos hL₁ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
    (hhalf.trans hb₀)) hβR
  have hh : 0 ≤ h := sub_nonneg.mpr (Auxiliary269.time_mono hst.le (susceptibility_lt_top hβ).ne)
  have hd₁ : d ≤ 1 := by
    have hl : 0 ≤ Real.log (1 / d) := by linarith
    simpa only [one_mul] using (le_div_iff₀ hd).mp ((Real.log_nonneg_iff (one_div_pos.mpr hd)).mp hl)
  have hratio := ratio_bound hd hd₁ ha hG hlow
  have hI : 0 ≤ integral := by
    apply intervalIntegral.integral_nonneg (show (βs : ℝ) ≤ β from hst.le)
    intro x hx
    have hs := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβR
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
      (flowG_nonneg hs)) (chiReal_pos hs).le
  refine ⟨boundary_integrable hL₁ hst.le hspos hβ, fun b hb =>
    ((boundary_le hL₁ ((ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ)).trans_lt ENNReal.ofReal_lt_top), ?_⟩
  intro k c hc hk
  have h₁ := (h₁ L (by omega) T history βs β hst hβ ht₀ ht hwin anchor anchor_covariant k
    (Or.inl ⟨c, hc, hk⟩)).2.2
  have h₂ := h₂ L (by omega) T history βs β hst hβ ht₀ ht hwin anchor anchor_covariant k
    (Or.inl ⟨c, hc, hk⟩)
  have h₃ := h₃ L (by omega) T history βs β hst hβ ht₀ ht hwin anchor anchor_covariant k
  have h₄ := h_mixed_contact_translation_kernel_bound L hL₁ βs β hst hβ k
  clear h_mixed_contact_translation_kernel_bound
  let M₀ := mixed L β k
  let w := weight L β anchor
  let S (A : Shape) := A.1.powerset.subtype Finset.Nonempty
  let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
  let b (A E : Shape) : ℂ := ((E.1.card / (A.1.card : ℝ) *
    ((coupling L βs β) {q | occurs A (present q) ∧ occurs E q.1 ∧ E.1 ⊆ A.1}).toReal /
    ((percolationMeasure L β) {ω | occurs A ω}).toReal : ℝ) : ℂ)
  have hback (A : Shape) (v : Shape → ℂ) : (∑' E, b A E * v E) = ∑ E ∈ S A, b A E * v E := by
    classical
    apply tsum_eq_sum
    intro E hE
    have hne : ¬ E.1 ⊆ A.1 := fun h => hE (by simpa [S])
    have hn : {q : Sample | occurs A (present q) ∧ occurs E q.1 ∧ E.1 ⊆ A.1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => hne h.2.2
    simp only [b, hn, measure_empty, ENNReal.toReal_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul]
  let D₀ (A : Shape) := attachRate L βs 1 A.1
  let ϑ := Real.exp (-h)
  let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
  let q := 1 + ϑ / 4
  let good (A E : Shape) (u v : Site) (p : Sample) : Prop :=
    let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ E.1) p.1 ∧ D₀ B ≤ q
    let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
      p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
    ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
  let contact (A E : Shape) :=
    if D₀ A ≤ 2 ∧ D₀ E ≤ 2 ∧ attachRate L β 1 E.1 ≤ 2 then
      ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
        ((coupling L βs β) {p | good A E u v p}).toReal * attachWeight L E.1 v
    else 0
  let P (A E : Shape) := (∑' z : Site, mFourier z k * (contact A (shift E z) : ℂ)) /
    ((chiReal L β * A.1.card * E.1.card : ℝ) : ℂ)
  have hcontact : ∀ A E, 0 ≤ contact A E := by
    intro A E
    dsimp only [contact]
    split_ifs
    · exact tsum_nonneg fun _ => tsum_nonneg fun _ =>
        mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg)
          (Auxiliary257.attachWeight_nonneg ..)
    · exact le_rfl
  have hDom : ∀ A E, contact A E ≤ Auxiliary77.contact L β A E := by
    intro A E
    dsimp only [contact]
    split_ifs
    · apply restricted_contact_bound hst.le
      intro x y p hp
      rcases hp with ⟨B', E', hx, hy, hlive, _, _, hpath⟩
      exact exterior_path (A.1 ∪ E.1) p (fun A' => (A'.1 : Set Site) ∈
        clustersOff (A.1 ∪ E.1) p.1 ∧ D₀ A' ≤ q) (fun _ hz => hz.1) hx hy hlive hpath
    · exact Auxiliary77.contact_nonneg ..
  have hP : ∀ A E, ‖P A E‖ ≤ 1 := restricted_kernel_bound hL₁ hβ k contact hcontact hDom
  have hM : ∀ A E, ‖M₀ A E‖ ≤ 1 := fun A E =>
    mixed_input_bound hL₁ hβ k A E ((h₄.1 A E).2.1.trans ((h₄.1 A E).2.2.trans (min_le_left _ _)))
  let u := fun A : Shape => normalizedMark L β k A.1
  have hφ : 0 < phi L β k := hc.trans_le (hk β ⟨hst.le, le_rfl⟩).1
  have hu : square w u = 1 := unit_square hβ anchor k hφ
  have hw : ∀ A, 0 ≤ w A := fun _ => ENNReal.toReal_nonneg
  let E₁ := G^4 * C₁ * Real.exp (4 * h) * (Real.sqrt (d / G^3) + (boundaryMass L β).toReal / G)
  let E₂ := C₂ * Real.exp (4 * h) * G * d
  let E₃ := C₃^2 * Real.exp (-h / 2) + C₃ / (c * G) * integral
  have hE₁ : (∑' A, ∑' E, ENNReal.ofReal (w A * w E) *
      ‖(∑ E' ∈ S A, b A E' * M₀ E' E) - M₀ A E‖ₑ ^ 2) ≤ ENNReal.ofReal E₁ := by
    change (∑' A, ∑' E, ENNReal.ofReal (w A * w E) *
      ‖(∑' E', b A E' * M₀ E' E) - M₀ A E‖ₑ ^ 2) ≤ ENNReal.ofReal E₁ at h₁
    simpa only [hback] using h₁
  have hE₂ : (∑' A, ∑' E, ENNReal.ofReal (w A * w E) *
      ‖∑ E' ∈ S A, b A E' * (M₀ E' E - P E' E)‖ₑ ^ 2) ≤ ENNReal.ofReal E₂ := by
    change (∑' A, ∑' E, ENNReal.ofReal (w A * w E) *
      ‖∑' E', b A E' * (M₀ E' E - P E' E)‖ₑ ^ 2) ≤ ENNReal.ofReal E₂ at h₂
    simpa only [hback] using h₂
  clear h₁ h₂
  have hunit (v : Shape → ℂ) (hv : square w v = 1) :
      square w (projectedOperate w M₀ u v) ≤ 16 *
        (ENNReal.ofReal E₁ + ENNReal.ofReal E₂ + ENNReal.ofReal (G^4 * E₃)) := by
    obtain ⟨hall, _, _, hlast⟩ := h₃ v hv true c hc hk
    have hfin := (hall β ⟨hst.le, le_rfl⟩).1
    let tr := finLift fun A => if hA : A.Nonempty then
      ∑' E, b ⟨A,hA⟩ E * operate w P v E else 0
    let z := clusterInner L β (normalizedMark L β k) tr
    let energy := ∑' A : Shape, ENNReal.ofReal (w A * chiReal L β / (A.1.card : ℝ)^2) *
      ‖(A.1.card : ℂ) * (tr A.1 - markProjection L β k tr A.1)‖ₑ ^ 2
    change energy < ⊤ at hfin
    simp only [Real.toNNReal_coe] at hlast
    change energy.toReal / chiReal L β / G^4 ≤ E₃ at hlast
    have henergy : energy = ENNReal.ofReal (chiReal L β) * square w
        (fun A => (∑ E ∈ S A, b A E * operate w P v E) - z * u A) := by
      dsimp only [energy, square]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro A
      rw [energy_factor (w A) (chiReal L β) (hw A) hχ.le _ (Finset.card_ne_zero.mpr A.2)]
      have htr : tr A.1 = ∑ E ∈ S A, b A E * operate w P v E := by
        dsimp only [tr]
        rw [finLift_coe, dite_eq_left A.2, hback]
      rw [markProjection, htr]
    have hEs : energy ≤ ENNReal.ofReal (chiReal L β * (G^4 * E₃)) := by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      apply ENNReal.ofReal_le_ofReal
      have hh' := (div_le_iff₀ hχ).mp ((div_le_iff₀ (pow_pos hG 4)).mp hlast)
      nlinarith only [hh']
    have hE : square w (fun A => (∑ E ∈ S A, b A E * operate w P v E) - z * u A) ≤
        ENNReal.ofReal (G^4 * E₃) := by
      rw [henergy, ENNReal.ofReal_mul hχ.le] at hEs
      exact (ENNReal.mul_le_mul_iff_right ((ENNReal.ofReal_pos.mpr hχ).ne') ENNReal.ofReal_ne_top).mp hEs
    exact assemble_unit w hw (Auxiliary77.weight_hasSum hβ anchor) M₀ P hM hP S b u v hu hv _ _ _ z hE₁ hE₂ hE
  let R := err₀ + C / (c * G) * integral
  have hR : 16 * (ENNReal.ofReal E₁ + ENNReal.ofReal E₂ + ENNReal.ofReal (G^4 * E₃)) ≤
      ENNReal.ofReal (G^4 * R) := by
    have hE₁₀ : 0 ≤ E₁ := by dsimp [E₁]; positivity
    have hE₂₀ : 0 ≤ E₂ := by dsimp [E₂]; positivity
    have hE₃₀ : 0 ≤ E₃ := by dsimp [E₃]; positivity
    rw [← ENNReal.ofReal_add hE₁₀ hE₂₀,
      ← ENNReal.ofReal_add (add_nonneg hE₁₀ hE₂₀) (mul_nonneg (pow_nonneg hG.le _) hE₃₀),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    apply ENNReal.ofReal_le_ofReal
    have hE₂R : E₂ ≤ G^4 * (C₂ * D * Real.exp (4*h) * Real.sqrt (d / G^3)) := by
      have ht₂ := mul_le_mul_of_nonneg_left hratio (show 0 ≤ G^4 * (C₂ * Real.exp (4*h)) by positivity)
      calc
        E₂ = G^4 * (C₂ * Real.exp (4 * h)) * (d / G^3) := by dsimp only [E₂]; field_simp
        _ ≤ _ := ht₂.trans_eq (by ring)
    have hC₂D : 16 * (C₁ + C₂ * D) ≤ C := by dsimp only [C]; nlinarith only [sq_nonneg C₃, hC₃]
    have hC₃sq : 16 * C₃^2 ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hC₂.le hD.le, hC₁, hC₃]
    have hC₃lin : 16 * C₃ ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hC₂.le hD.le, hC₁, sq_nonneg C₃]
    calc
      _ ≤ 16 * (E₁ + G^4 * (C₂ * D * Real.exp (4*h) * Real.sqrt (d / G^3)) + G^4 * E₃) := by gcongr
      _ ≤ G^4 * (16 * C₃^2 * Real.exp (-h/2) + 16 * (C₁ + C₂ * D) * Real.exp (4*h) *
          (Real.sqrt (d/G^3) + (boundaryMass L β).toReal/G) + (16 * C₃) / (c * G) * integral) := by
        have hpos : 0 ≤ G^4 * (16 * C₂ * D * Real.exp (4 * h) * ((boundaryMass L β).toReal / G)) := by positivity
        refine (le_add_of_nonneg_right hpos).trans_eq ?_
        dsimp only [E₁, E₃]
        ring
      _ ≤ _ := by dsimp [R, err₀]; gcongr
  have hball (v : Shape → ℂ) (hv : square w v ≤ 1) :
      square w (projectedOperate w M₀ u v) ≤ ENNReal.ofReal (G^4 * R) :=
    (assemble_ball w hw M₀ u _ hunit v hv).trans hR
  have hvec (f : clusterHilbert L β k) (hf : size β f.1 ≤ 1) :
      size β (left β k f.1) ≤ ENNReal.ofReal R ^ (1 / 2 : ℝ) := by
    let v := fun A : Shape => f.1 A.1
    have hv : square w v = volumeBiased L β (fun A => ‖f.1 A‖ₑ ^ 2) := by
      refine square_sum hβ f.1 ?_
      intro A
      rw [rep, eval_shift f.2.1, norm_mul, Auxiliary77.phase_norm, one_mul]
    have hv₁ : square w v ≤ 1 := by
      rw [hv]
      have hh := pow_le_pow_left' hf 2
      simpa only [size, half_sq, one_pow] using hh
    have hvs := (weighted_square_eq hw (ne_top_of_le_ne_top ENNReal.one_ne_top hv₁)).1
    have hblock (A : Shape) := (h₄.2 f.1 f.2 A).2
    have hnorm := projected_shape hβ hG anchor k hφ f.1 f.2.1 hvs hM hblock
    have hh := hball v hv₁
    rw [hnorm, ENNReal.ofReal_mul (pow_nonneg hG.le _)] at hh
    have hbound := (ENNReal.mul_le_mul_iff_right
      ((ENNReal.ofReal_pos.mpr (pow_pos hG 4)).ne') ENNReal.ofReal_ne_top).mp hh
    exact ENNReal.rpow_le_rpow hbound (by norm_num)
  have hOp : op β k (left β k) ≤ ENNReal.ofReal R ^ (1 / 2 : ℝ) :=
    iSup_le fun f => iSup_le fun hf => hvec f hf
  simpa only [half_sq] using pow_le_pow_left' hOp 2

end Z6
