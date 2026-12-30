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

import Z6.Proofs.TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux8
import Z6.Proofs.CenteredContactContractionAux2

/-! # The gain bound of the transported admissible mark -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2342

open Auxiliary77 (Site Shape shift)

/-- The lift of a covariant shape function is covariant. -/
theorem lift_cov {θ : UnitAddTorus (Fin 6)} {g : Shape → ℂ} (hg : Auxiliary831.Cov θ g) :
    IsCovariant θ (Auxiliary831.lift g) := by
  have lift_at (A : Shape) : Auxiliary831.lift g A.1 = g A := by simp [Auxiliary831.lift, finLift_coe, A.2]
  intro A hA z
  obtain ⟨D, rfl⟩ := hA.exists_finset_coe
  by_cases hD : D.Nonempty
  · let B : Shape := ⟨D, hD⟩
    have he : z +ᵥ (D : Set Site) = ((shift B z).1 : Set Site) := by
      rw [Auxiliary120.coe_shift, show B.1 = D from rfl]
      ext x
      simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm z]
    rw [he, lift_at, show D = B.1 by rfl, lift_at]
    exact hg B z
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
    have he : Auxiliary831.lift g ((∅ : Finset Site) : Set Site) = 0 := by
      rw [Auxiliary831.lift, finLift_coe]
      simp
    rw [Finset.coe_empty] at he ⊢
    rw [Set.vadd_set_empty, he, mul_zero]

/-- The lift of a bounded shape function is bounded. -/
theorem lift_bound {g : Shape → ℂ} {R : ℝ} (hR : 0 ≤ R) (hg : ∀ A, ‖g A‖ ≤ R) (K : Set Site) :
    ‖Auxiliary831.lift g K‖ ≤ R := by
  by_cases hK : K.Finite
  · obtain ⟨D, rfl⟩ := hK.exists_finset_coe
    by_cases hD : D.Nonempty
    · have h : Auxiliary831.lift g (D : Set Site) = g ⟨D, hD⟩ := by
        simp [Auxiliary831.lift, finLift_coe, hD]
      rw [h]
      exact hg _
    · simp [Auxiliary831.lift, finLift_coe, hD, hR]
  · simp [Auxiliary831.lift, finLift, hK, hR]

/-- The gain bound `∑ gain ≤ G(b) χ(b)² (N/2 + C c⁻¹ G³ ε(b))` from the conclusion of op:mixed. -/
theorem piece_R3 (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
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
          ∀ b ∈ Set.Icc βs β,
            let pair (A B : Shape) := if A = B then 0 else
              ENNReal.ofReal (w b A * chiReal L b / (A.1.card : ℝ) ^ 2) * mergeRate L A.1 B.1 *
                percolationMeasure L b {ω | occurs A ω ∧ occurs B ω} /
                percolationMeasure L b {ω | occurs A ω}
            let gain (ab : Shape × Shape) := (pair ab.1 ab.2).toReal * (conj (H p b ab.1) * H p b ab.2).re
            (∑' ab, gain ab) ≤ flowG L b * chiReal L b ^ 2 *
              (N p b / 2 + C / c * G ^ 3 * (boundaryMass L b).toReal)
 := by
  obtain ⟨C, hC, L₁, hin⟩ := h_in
  refine ⟨4 * C ^ 2, by positivity, max L₁ 1, ?_⟩
  intro L hL T history βs β hst hβ ht₀ ht h d hwin Site Shape shift anchor hanchor w Mark size op
    B perp left both law present occurs coeff back ϑ D U q law' good plusContact plus k v hv Kv
    transported H energy G N p c hc hif b hb pair gain
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst.le).trans_lt hβ
  have hb' : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
  obtain ⟨hk, -⟩ := hin L (le_of_max_le_left hL) T history βs β hst hβ ht₀ ht hwin anchor hanchor
  have hrowK := (hk k).2.2.1
  have hG0 : 0 ≤ G := flowG_nonneg (by simpa using hβ)
  have hM : 0 ≤ C * G ^ (3 / 2 : ℝ) := by positivity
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
  have hback : ∀ A, ‖Auxiliary831.back L βs b Kv A‖ ≤ C * G ^ (3 / 2 : ℝ) := back_bound hM havg hall
  have htr : transported b = Auxiliary831.lift (Auxiliary831.back L βs b Kv) := rfl
  have hfS : ∀ K, ‖transported b K‖ ≤ C * G ^ (3 / 2 : ℝ) := by
    intro K
    rw [htr]
    exact lift_bound hM hback K
  have hfcov : IsCovariant k (transported b) := by
    rw [htr]
    exact lift_cov (Auxiliary831.cov_back hcov L βs b)
  have hfH : transported b ∈ clusterHilbert L b k :=
    ⟨hfcov, Auxiliary1020.nsq_lt_top_of_bound hb' hfS⟩
  have hφ : p = true → 0 < phi L b k := by
    intro hpt
    subst hpt
    exact hc.trans_le (hif b hb).1
  have hgain := GS.gain_instance hL1 hb' (a := anchor) hanchor hfH hM hfS p hc (by
    cases p
    · exact ⟨hif.1, hif.2 b hb⟩
    · exact hif b hb)
  have ho (A : Shape) : {ω | occurs A ω} = Auxiliary150.atom ∅ A :=
    Set.ext fun _ => Auxiliary150.atom_empty_iff.symm
  have hp : pair = Auxiliary831.pair L b anchor := by
    funext A B
    have hj : {ω | occurs A ω ∧ occurs B ω} = Auxiliary150.atom ∅ A ∩ Auxiliary150.atom ∅ B :=
      congrArg₂ (· ∩ ·) (ho A) (ho B)
    dsimp only [pair]
    rw [ho, hj]
    rfl
  have hsum : (∑' ab, gain ab) = ∑' q, Auxiliary831.gain L b anchor (fun A => (A.1.card : ℂ) *
      (transported b A.1 - if p then markProjection L b k (transported b) A.1 else 0)) q := by
    dsimp only [gain]
    rw [hp]
  have hFcov : IsCovariant k
      (fun K => transported b K - if p then markProjection L b k (transported b) K else 0) := by
    cases p
    · simpa using hfcov
    · exact (GS.perp_data hb' hfH (hφ rfl)).1.1
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb')
  have hN : N p b = (Auxiliary265.nsq L b
      (fun K => transported b K - if p then markProjection L b k (transported b) K else 0)).toReal := by
    have hE : energy p b = Auxiliary831.energy L b anchor (fun A => (A.1.card : ℂ) *
        (transported b A.1 - if p then markProjection L b k (transported b) A.1 else 0)) := rfl
    have he := GS.energy_sq hb' anchor hFcov
    dsimp only [N]
    rw [Real.toNNReal_coe, hE, he, ENNReal.toReal_mul, ← chiReal_coe]
    field_simp
  have hpow : (G ^ (3 / 2 : ℝ)) ^ 2 = G ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hG0]
    norm_num
  rw [hsum]
  refine hgain.trans (le_of_eq ?_)
  rw [hN, mul_pow, hpow]
  ring

end Auxiliary2342
end Z6
