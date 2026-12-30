module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux
import Z6.Proofs.TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux3
import Z6.Proofs.TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux4
import Z6.Proofs.BackwardAdditiveMarkDissipation
import Z6.Assembly.BackwardAveragingFourierAdjoint
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Proofs.ProjectedAttachmentOperatorTransportAux
public import Z6.Proofs.AdmissibleKernelSchurBoundsAux
public import Z6.Proofs.MixedContactPathSeriesDominationAux
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Proofs.FourierVarianceThresholds
public import Z6.Proofs.BackwardAdditiveMarkDissipationAux
import all Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.GeneratorAux
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Model.Monotonicity
import Z6.Evolution.PhiBounds
import Z6.Bridge.Moments
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.BoxTruncation
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Evolution.ContactoperatorSelfAdjointAux
import all Z6.Proofs.AdmissibleKernelSchurBoundsAux
import all Z6.Proofs.BackwardAdditiveMarkDissipationAux
import all Z6.Proofs.MixedContactPathSeriesDominationAux

/-! # The pointwise bound and the initial value of the transported mark -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2342

/-- The termwise energy comparison at the start of the transport. -/
theorem start_term (w χ : ℝ) (hw : 0 ≤ w) (hχ : 0 ≤ χ) (n : ℕ) (hn : 0 < n) (x y : ℂ)
    (hxy : ‖x‖ ≤ ‖y‖) :
    ENNReal.ofReal (w * χ / (n : ℝ) ^ 2) * ‖(n : ℂ) * x‖ₑ ^ 2 ≤
      ENNReal.ofReal χ * (ENNReal.ofReal w * ‖y‖ₑ ^ 2) := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_mul hχ]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul, Complex.norm_natCast]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
  have he : w * χ / (n : ℝ) ^ 2 * ((n : ℝ) * ‖x‖) ^ 2 = w * χ * ‖x‖ ^ 2 := by
    field_simp
  rw [he]
  nlinarith [mul_nonneg hw hχ]

/-- The pointwise bound `‖H false b A‖ ≤ C G^(3/2) |A|` from the 2→∞ row bound of op:mixed,
covariance, and backward averaging. -/
theorem piece_R1 (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (h_in :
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
            d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2))) :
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
          ∀ b ∈ Set.Icc βs β, ∀ A, 0 < w b A → ‖H false b A‖ ≤ C * G ^ (3 / 2 : ℝ) * A.1.card := by
  obtain ⟨C, hC, L₁, hin⟩ := h_in
  refine ⟨C, hC, max L₁ 1, ?_⟩
  intro L hL T history βs β hst hβ ht₀ ht h d hwin Site Shape shift anchor hanchor w Mark size op
    B perp left both law present occurs coeff back ϑ D U q law' good plusContact plus k v hv Kv
    transported H G p c hc hif b hb A hA
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst.le).trans_lt hβ
  have hb' : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
  obtain ⟨hk, -⟩ := hin L (le_of_max_le_left hL) T history βs β hst hβ ht₀ ht hwin anchor hanchor
  have hrowK := (hk k).2.2.1
  have hM : 0 ≤ C * G ^ (3 / 2 : ℝ) := by
    have : 0 ≤ G := flowG_nonneg (by simpa using hβ)
    positivity
  have hcov : Auxiliary831.Cov k Kv := by
    apply Auxiliary831.cov_op L βs β q (fun A => U A ≤ 2) _ anchor k v
    intro A z
    dsimp only [U]
    rw [Auxiliary153.shift_image, Auxiliary149.seed_zero_shift]
  have hrow : ∀ A, 0 < Auxiliary77.weight L βs anchor A → ‖Kv A‖ ≤ C * G ^ (3 / 2 : ℝ) := by
    intro A hA
    exact row_bound (w β) (fun _ => ENNReal.toReal_nonneg) (plus k A) v hM (hrowK A hA) hv
  have hall := cov_bound hβs hanchor hcov hrow
  have havg : Auxiliary831.avg L βs b := fun A hA =>
    let h' := (Z6.backward_averaging_fourier_adjoint hL1 hb.1 hb' anchor hanchor).1 A hA
    ⟨h'.1, h'.2.1, h'.2.2.1⟩
  have hback := back_bound hM havg hall A
  have hH : H false b A = (A.1.card : ℂ) * Auxiliary831.back L βs b Kv A := by
    simp only [H, transported, Bool.false_eq_true, ite_false, sub_zero]
    rw [finLift_coe, dite_eq_left_of_eq_true (eq_true A.2)]
  rw [hH, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right hback (Nat.cast_nonneg _)

/-- The initial value `N(s) ≤ C² G⁴` from the operator bound of op:mixed. The projected energy is at
most the unprojected one (the projection coefficient minimizes the energy). -/
theorem piece_R2 (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (h_in :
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
            d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2))) :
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
          N p βs ≤ C ^ 2 * G ^ 4 := by
  obtain ⟨C, hC, L₁, hin⟩ := h_in
  obtain ⟨N₀, hN₀⟩ := Auxiliary831.start_positive (δ := δ) (M := M) (K := K) (K' := K') hc₀ hc₀₁
  refine ⟨C, hC, max L₁ N₀, ?_⟩
  intro L hL T history βs β hst hβ ht₀ ht h d hwin Site Shape shift anchor hanchor w Mark size op
    B perp left both law present occurs coeff back ϑ D U q law' good plusContact plus k v hv Kv
    transported H energy G N p c hc hif
  obtain ⟨hL1, hpos⟩ := hN₀ L (le_of_max_le_right hL)
  have hspos : 0 < βs := hpos T history βs β hβ ht₀ ht hwin
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst.le).trans_lt hβ
  obtain ⟨hk, -⟩ := hin L (le_of_max_le_left hL) T history βs β hst hβ ht₀ ht hwin anchor hanchor
  have hop := (hk k).2.1
  have hG : 0 ≤ G := flowG_nonneg (by simpa using hβ)
  have hB : 0 ≤ C * G ^ 2 := by positivity
  obtain ⟨hr, hK1⟩ := Auxiliary831.rows hL1 hst.le hβ D q (fun A => U A ≤ 2) anchor k v hv
  have hl2 := op_l2 (w βs) (w β) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (plus k) v hB hop (fun A _ => hr A) hv
  have hχ : 0 < chiReal L βs := chiReal_pos (by simpa using hβs)
  -- the unprojected energy at the start
  have hE : energy false βs ≤ ENNReal.ofReal (chiReal L βs) * ENNReal.ofReal ((C * G ^ 2) ^ 2) := by
    refine le_trans ?_ (mul_le_mul' le_rfl hl2)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    have hHA : H false βs A = (A.1.card : ℂ) * Auxiliary831.back L βs βs Kv A := by
      simp only [H, transported, Bool.false_eq_true, ite_false, sub_zero]
      rw [finLift_coe, dite_eq_left_of_eq_true (eq_true A.2)]
    rw [hHA]
    exact start_term _ _ ENNReal.toReal_nonneg hχ.le _ A.2.card_pos _ _ (back_self_le Kv A)
  have hNf : N false βs ≤ C ^ 2 * G ^ 4 := by
    have hfin : ENNReal.ofReal (chiReal L βs) * ENNReal.ofReal ((C * G ^ 2) ^ 2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 := ENNReal.toReal_mono hfin hE
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hχ.le, ENNReal.toReal_ofReal (by positivity)] at h1
    change (energy false (βs : ℝ).toNNReal).toReal / chiReal L βs ≤ _
    rw [Real.toNNReal_coe, div_le_iff₀ hχ]
    nlinarith
  cases p
  · exact hNf
  · -- the projected energy is at most the unprojected one
    have hdata : Auxiliary831.Data L βs anchor Kv k := by
      refine ⟨hL1, hspos, hanchor, hK1, ?_, ?_, ?_⟩
      · apply Auxiliary831.cov_op L βs β q (fun A => U A ≤ 2) _ anchor k v
        intro A z
        dsimp only [U]
        rw [Auxiliary153.shift_image, Auxiliary149.seed_zero_shift]
      · intro u y huy hy A hA
        have h' := (Z6.backward_averaging_fourier_adjoint hL1 huy hy anchor hanchor).1 A hA
        exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
      · intro y hy hy' A hA
        have h₁ : 0 < percolationMeasure L y {ω | occurs A ω} := by
          rw [show {ω | occurs A ω} = Auxiliary150.atom ∅ A from Set.ext fun _ => Auxiliary150.atom_empty_iff.symm]
          exact hA
        exact ((Z6.backward_averaging_fourier_adjoint hL1 hy hy' anchor hanchor).1 A h₁).2.2.2 k
    have hq := Auxiliary831.quad hdata le_rfl hβs (Auxiliary831.pr L βs βs Kv k)
    have hmt : Auxiliary831.mark L βs k true (Auxiliary831.back L βs βs Kv) =
        Auxiliary831.F L βs βs Kv k (Auxiliary831.pr L βs βs Kv k) := Auxiliary831.mark_eq L βs βs k true Kv hβs
    have hmf : Auxiliary831.mark L βs k false (Auxiliary831.back L βs βs Kv) = Auxiliary831.F L βs βs Kv k 0 :=
      Auxiliary831.mark_eq L βs βs k false Kv hβs
    have hEt : (energy true βs).toReal = Auxiliary831.EZ anchor L βs Kv k (Auxiliary831.pr L βs βs Kv k) βs := by
      simp only [Auxiliary831.EZ, Real.toNNReal_coe]
      rw [← hmt]
      rfl
    have hEf : (energy false βs).toReal = Auxiliary831.EZ anchor L βs Kv k 0 βs := by
      simp only [Auxiliary831.EZ, Real.toNNReal_coe]
      rw [← hmf]
      rfl
    have hφ : 0 < phi L βs k := Auxiliary831.phiPos hL1 hβs k
    have hle : (energy true βs).toReal ≤ (energy false βs).toReal := by
      rw [hEt, hEf, hq]
      have hre : (conj (Auxiliary831.pr L βs βs Kv k) * Auxiliary831.pr L βs βs Kv k).re =
          ‖Auxiliary831.pr L βs βs Kv k‖ ^ 2 := by
        rw [Complex.conj_mul']
        norm_cast
      rw [hre]
      nlinarith [mul_pos hχ hφ, sq_nonneg ‖Auxiliary831.pr L βs βs Kv k‖]
    refine le_trans ?_ hNf
    change (energy true (βs : ℝ).toNNReal).toReal / chiReal L βs ≤
      (energy false (βs : ℝ).toNNReal).toReal / chiReal L βs
    rw [Real.toNNReal_coe]
    exact div_le_div_of_nonneg_right hle hχ.le

end Auxiliary2342
end Z6
