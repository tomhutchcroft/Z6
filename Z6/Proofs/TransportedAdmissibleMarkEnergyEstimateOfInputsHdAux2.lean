module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux
import Z6.Assembly.BackwardAdditiveMarkDissipation
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Assembly of the transported admissible mark energy estimate

`assembly` derives the full statement of `transported_admissible_mark_energy_estimate` from three
estimates of the proof in the paper: the pointwise bound `|F_l(A)| ≤ C₀ G^(3/2) a`, the initial
value `N(s) ≤ C₀² G⁴`, and the gain bound. They are proved in
`TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux5` (`piece_R1`, `piece_R2`) and
`TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux9` (`piece_R3`).
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2342

/-- The derivative step: `E' = S - l/2` with `l ≥ 0` and `S ≤ G χ² (N/2 + K ε)` give
`E'/(G χ²) - N + N/2 ≤ K ε`. -/
theorem deriv_step {E' S l Nb Gb χb K ε : ℝ} (hE' : E' = S - l / 2) (hl : 0 ≤ l)
    (hq : 0 < Gb * χb ^ 2) (hS : S ≤ Gb * χb ^ 2 * (Nb / 2 + K * ε)) :
    E' / (Gb * χb ^ 2) - Nb + Nb / 2 ≤ K * ε := by
  have h1 : E' / (Gb * χb ^ 2) ≤ Nb / 2 + K * ε := by
    rw [div_le_iff₀ hq]
    nlinarith
  linarith

/-- Assembly of op:transport#positive-part-dissipation from three estimates: `hR1` the pointwise
bound of the transported mark, `hR2` the initial value `N(s) ≤ C² G⁴` (op:mixed operator bound),
`hR3` the gain bound. -/
theorem assembly
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hR1 :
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
        let G := flowG L β
        ∀ (p : Bool) (c : ℝ), 0 < c →
          (if p then ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16
           else c = 1 ∧ ∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
          ∀ b ∈ Set.Icc βs β, ∀ A, 0 < w b A → ‖H false b A‖ ≤ C * G ^ (3 / 2 : ℝ) * A.1.card)
    (hR2 :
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
        ∀ (p : Bool) (c : ℝ), 0 < c →
          (if p then ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16
           else c = 1 ∧ ∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
          N p βs ≤ C ^ 2 * G ^ 4)
    (hR3 :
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
        ∀ (p : Bool) (c : ℝ), 0 < c →
          (if p then ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16
           else c = 1 ∧ ∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
          ∀ b ∈ Set.Icc βs β,
            let pair (A B : Shape) := if A = B then 0 else
              ENNReal.ofReal (w b A * chiReal L b / (A.1.card : ℝ) ^ 2) * mergeRate L A.1 B.1 *
                percolationMeasure L b {ω | occurs A ω ∧ occurs B ω} /
                percolationMeasure L b {ω | occurs A ω}
            let gain (ab : Shape × Shape) := (pair ab.1 ab.2).toReal * (conj (H p b ab.1) * H p b ab.2).re
            (∑' ab, gain ab) ≤ flowG L b * chiReal L b ^ 2 *
              (N p b / 2 + C / c * G ^ 3 * (boundaryMass L b).toReal)) :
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
      N p β / G ^ 4 ≤ C ^ 2 * Real.exp (-h / 2) + C / (c * G) * ∫ b in (βs : ℝ)..(β : ℝ), J b := by
  obtain ⟨C₁, hC₁, L₁, hR1⟩ := hR1
  obtain ⟨C₂, hC₂, L₂', hR2⟩ := hR2
  obtain ⟨C₃, hC₃, L₃, hR3⟩ := hR3
  let C := max (max C₁ C₂) C₃
  have hC : 0 < C := lt_max_of_lt_right hC₃
  have h1C : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h2C : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h3C : C₃ ≤ C := le_max_right _ _
  obtain ⟨L₂, hdiss⟩ := backward_additive_mark_dissipation δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lr, hr⟩ := stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Nn, hNn⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (max 11 (-Real.log c₀)))
  refine ⟨C, hC, max (max (max L₁ L₂') (max L₃ L₂)) (max Lr (max 1 Nn)), ?_⟩
  intro L hL T history βs β hst hβ ht₀ ht h d hwin Site Shape shift anchor hanchor w Mark size op
    B perp left both law present occurs coeff back ϑ D U q law' good plusContact plus k v hv Kv
    transported H energy G N J p c hc hif
  have hL1 : 1 ≤ L := by omega
  have hR1 := hR1 L (by omega) T history βs β hst hβ ht₀ ht hwin anchor hanchor k v hv p c hc hif
  have hR2 := hR2 L (by omega) T history βs β hst hβ ht₀ ht hwin anchor hanchor k v hv p c hc hif
  have hR3 := hR3 L (by omega) T history βs β hst hβ ht₀ ht hwin anchor hanchor k v hv p c hc hif
  have hdiss' := hdiss L (by omega) T history βs β hst hβ ht₀ ht hwin anchor hanchor k v hv p
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hG : 0 < G := Auxiliary243.flowG_pos hL1 hβ
  have hR1' : ∀ b ∈ Set.Icc βs β, ∀ A, 0 < w b A →
      ‖H false b A‖ ≤ C * G ^ (3 / 2 : ℝ) * A.1.card := fun b hb A hA =>
    (hR1 b hb A hA).trans (by gcongr)
  have hR2' : N p βs ≤ C ^ 2 * G ^ 4 := hR2.trans (by gcongr)
  obtain ⟨b₀, hhalf, hb₀, htime₀⟩ := Auxiliary269.exists_entry_time hL1 hβ ht₀
  let e := b₀.toNNReal
  have heq : (e : ℝ) = b₀ := Real.coe_toNNReal _ (by linarith)
  have he : (e : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal, heq]
    exact (ENNReal.ofReal_le_ofReal hb₀).trans_lt hβR
  have he₀ : flowTime L e = entryS0 L := by rwa [heq]
  have hehalf : (1 / 2 : ℝ) ≤ e := by rwa [heq]
  have het : e ≤ β := NNReal.coe_le_coe.mp (by rwa [heq])
  have hrec := (hr L (by omega) T history e he he₀ β hβ ht₀ ht).2
  have hspos : 0 < βs := window_left_pos (s := βs) hL1 hc₀ hc₀₁ history he he₀ hehalf het hβ ht₀
    hrec (hNn L (by omega)) hwin
  have hpos : (0 : ℝ) < βs := hspos
  have hpt : ∀ b ∈ Set.Icc βs β, energy p b < ⊤ ∧
      (∀ A, 0 < w b A → ‖H false b A‖ ≤ C * G ^ (3 / 2 : ℝ) * A.1.card) ∧
      ∃ D : ℝ, HasDerivWithinAt (N p) (D * flowG L b * chiReal L b) (Set.Ici (βs : ℝ)) b ∧
        D + N p b / 2 ≤ C / c * G ^ 3 * (boundaryMass L b).toReal := by
    intro b hb
    obtain ⟨-, -, -, hfin, hder⟩ := hdiss' b hb
    refine ⟨hfin, hR1' b hb, ?_⟩
    have hb0 : (0 : ℝ) < b := lt_of_lt_of_le hpos (by exact_mod_cast hb.1)
    have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
    have hχb : 0 < chiReal L b := chiReal_pos hbc
    have hGb : 0 < flowG L b := Auxiliary243.flowG_pos hL1 ((ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ)
    refine ⟨_, div_chi_hasDerivWithinAt hL1 hb0 hbc hder, ?_⟩
    refine deriv_step rfl ENNReal.toReal_nonneg (by positivity) ((hR3 b hb).trans ?_)
    gcongr
  have hode : ∀ x ∈ Set.Icc (βs : ℝ) β, ∃ Dx : ℝ,
      HasDerivWithinAt (N p) (Dx * (flowG L x * chiReal L x)) (Set.Ici (βs : ℝ)) x ∧
      Dx + N p x / 2 ≤ C / c * G ^ 3 * (boundaryMass L x.toNNReal).toReal := by
    intro x hx
    have hx0 : 0 ≤ x := hpos.le.trans hx.1
    have hb : x.toNNReal ∈ Set.Icc βs β :=
      ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]; exact hx.1,
       by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]; exact hx.2⟩
    obtain ⟨-, -, Dx, hDx, hle⟩ := hpt x.toNNReal hb
    rw [Real.coe_toNNReal _ hx0] at hDx hle
    exact ⟨Dx, by rw [← mul_assoc]; exact hDx, hle⟩
  choose! Dv hDv hDle using hode
  have hJint : IntervalIntegrable J volume (βs : ℝ) (β : ℝ) :=
    boundary_integrable hL1 hst.le hspos hβ
  have hJ' : IntervalIntegrable (fun x => Real.exp (-(flowTime L β - flowTime L x) / 2) *
      (boundaryMass L x.toNNReal).toReal * (flowG L x * chiReal L x)) volume (βs : ℝ) (β : ℝ) := by
    refine hJint.congr fun x _ => ?_
    simp only [J]
    ring
  have hfin := ode_integrate (a := βs) (b := β) (K := C / c * G ^ 3) (N := N p)
    (t := flowTime L) (g := fun x => flowG L x * chiReal L x)
    (ε := fun x => (boundaryMass L x.toNNReal).toReal) (Dv := Dv)
    (show (βs : ℝ) ≤ β from hst.le) hDv
    (fun x hx => (flowTime_hasDerivAt (hpos.trans_le hx.1)
      ((ENNReal.ofReal_le_ofReal hx.2).trans_lt hβR)).hasDerivWithinAt)
    (fun x hx => by
      have hs := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβR
      exact mul_nonneg (flowG_nonneg hs) (chiReal_pos hs).le)
    hDle hJ'
  have hI : (∫ x in (βs : ℝ)..(β : ℝ), Real.exp (-(flowTime L β - flowTime L x) / 2) *
      (boundaryMass L x.toNNReal).toReal * (flowG L x * chiReal L x)) =
      ∫ b in (βs : ℝ)..(β : ℝ), J b := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [J]
    ring
  rw [hI] at hfin
  refine ⟨hpt, hR2', hJint, ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < G ^ 4)]
  have hexp := Real.exp_pos (-h / 2)
  have hhh : Real.exp (-(flowTime L β - flowTime L βs) / 2) = Real.exp (-h / 2) := rfl
  rw [hhh] at hfin
  calc N p β ≤ Real.exp (-h / 2) * N p βs + C / c * G ^ 3 * ∫ b in (βs : ℝ)..(β : ℝ), J b := hfin
    _ ≤ Real.exp (-h / 2) * (C ^ 2 * G ^ 4) + C / c * G ^ 3 * ∫ b in (βs : ℝ)..(β : ℝ), J b := by
      gcongr
    _ = _ := by
      field_simp

end Auxiliary2342
end Z6
