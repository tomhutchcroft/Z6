module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.External.Russo

import all Z6.Proofs.ClockGenuineTwoContactPathIdentity
import all Z6.Proofs.ClockOrderedContactSwitching
import Z6.Proofs.ClockTestedTwoContactBlockProfile
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Assembly.PhiBounds
import Z6.Assembly.LabelledParityExchange
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.SwitchingLemma
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux3
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux4
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux

import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Assembly.ChiBijection
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.ExplorationScore
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MomentGenerator
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Evolution.StoppedPositiveLossBounds
import Z6.Evolution.StoppedRangeSmallness
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedScalarRatios
import Z6.Evolution.StoppedScaleWindow
import Z6.Proofs.ClockEntryReciprocalCouplingAndLogWindow
import Z6.Proofs.ClockStoppedGrowthLowerBound
import Z6.Proofs.ClockStoppedScaleConsequences
import Z6.Proofs.ClockThinningExactIntensityShift
import Z6.Proofs.ClockThinningPastLogTimeWindow
import all Z6.Proofs.ClockThinnedTwoPointProfile
import all Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ClockDisplacementPairLossAndMass
import Z6.Assembly.ClockFiniteOpenBondExpectationDerivative
import Z6.Assembly.SwitchingLemma
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.ClockConnectionThinningInequality
import Z6.Proofs.ClockExpectedOrderedTwoBondCutCount
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Proofs.ClockThinningInequalityFreeBoxLimit
import Z6.Proofs.ThinnedConnectionScaleAndErrorMass
import all Z6.Proofs.SequentialClusterExposureCoupling
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
import all Z6.Proofs.OddFirstPathSharedBoundaryBoundAux
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import all Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.BetaDifferenceOnCommonBoundaryWindow
import Z6.Assembly.CommonBoundaryMiddleClusterMarginal
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.GhostHittingScoreDerivativeBound
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.StoppedScaleWindow
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumeTransport
import Z6.Proofs.CommonBoundaryDyadicShellSum
import Z6.Proofs.CommonBoundaryLargeMiddleMass
import Z6.Proofs.CommonBoundaryMassBound
import Z6.Proofs.CommonBoundaryShellContactRateComparison
import Z6.Proofs.CommonBoundaryShellFutureVolumeMoment
import Z6.Proofs.CommonBoundarySmallMiddleMass
import Z6.Proofs.CommonBoundarySmallRateOverlap
import Z6.Proofs.FutureVolumeSquareRootTransport
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Proofs.GhostHittingFreeBoxLimit
import Z6.Proofs.GhostHittingIntensityComparison
import Z6.Proofs.PrimitiveBoundaryMassEstimates
import Z6.Proofs.SmallSeedBiasedComparison
import Z6.Proofs.SmallSeedIntensityAndLikelihood
import Z6.Proofs.SmallSeedStoppedLikelihoodBound
import Z6.Proofs.SmallSeedTiltedQueryBounds
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux6

public section
open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate BigOperators
namespace Z6.Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB
noncomputable section
variable {L k d : ℕ} {β : ℝ≥0}
open Auxiliary164.Ex (atom cell cut cut_all cut_off hit_all hit_off joint mem_atom mem_cell sides)

private lemma both_parities {k : ℕ} (i : Fin (2*k)) :
    ∃ j : Fin k, i = Auxiliary170.even j ∨ i = Auxiliary170.odd j := by
  refine ⟨Auxiliary170.half i, ?_⟩
  by_cases h : i.val % 2 = 0
  · exact Or.inl (Fin.ext (by simp [Auxiliary170.even, Auxiliary170.half]; omega))
  · exact Or.inr (Fin.ext (by simp [Auxiliary170.odd, Auxiliary170.half]; omega))
private abbrev lawG (g : ContactGraph) := Auxiliary576.genuineLaw (ι := Fin g.n)
private abbrev etaG (g : ContactGraph) : EN g → (Fin g.n → Finset Site) → Effective g :=
  fun ω _ _ => ω none
-- Split the shared configuration by the odd clusters and then expose the even
-- clusters outside their union, recording their internal open bonds.
private lemma genuine_atom {k : ℕ} (B C : Fin k → FiniteShape) :
    let g := ContactGraph.cycle k
    let S := combineParity k false (C,B)
    let U := Auxiliary576.unionShapes (fun i => (B i).1)
    exposureAtom (lawG g) (etaG g) S =
      Function.eval none ⁻¹' (distinctCells Set.univ B ∩ distinctCells (Set.univ \ (U : Set Site)) C) := by
  intro g S U
  ext ω
  let ξ := ω none
  have full (A : FiniteShape) : ξ ∈ Auxiliary164.Ex.cell Set.univ A.1 A.2 ↔
      (A.1 : Set Site) ∈ clusters ξ ∧ Auxiliary164.Ex.records A.1 A.2 ξ := by
    rw [Auxiliary164.Ex.mem_cell, Auxiliary164.Ex.cut_all, Auxiliary164.Ex.hit_all]
  have out (hB : ξ ∈ distinctCells Set.univ B) (A : FiniteShape) :
      ξ ∈ Auxiliary164.Ex.cell (Set.univ \ (U : Set Site)) A.1 A.2 ↔
        ((A.1 : Set Site) ∈ clusters ξ ∧ A.1 ∉ Set.range (fun i => (B i).1)) ∧
          Auxiliary164.Ex.records A.1 A.2 ξ := by
    have HB : ξ ∈ Auxiliary576.distinctEvent ∅ (fun i => (B i).1) :=
      ⟨fun i => (Auxiliary576.off_empty _ _).mpr ((full _).mp (hB.2 i)).1, hB.1⟩
    rw [Auxiliary164.Ex.mem_cell, Auxiliary164.Ex.hit_off, Auxiliary164.Ex.cut_off]
    refine (and_congr_right fun hA => ?_).trans (and_congr_left fun _ => Auxiliary576.outside_iff _ HB _)
    have hdis := Auxiliary57.clustersOff_disjoint_seed U ξ hA
    unfold Auxiliary164.Ex.records
    refine forall_congr' fun e => ?_
    by_cases hi : ∀ x ∈ e.1, x ∈ A.1
    · have hs : ¬ ∃ x ∈ U, x ∈ e.1 := fun ⟨x,hx,he⟩ =>
        Set.disjoint_left.mp hdis (hi x he) hx
      simp [closeAt, hs]
    · simp [hi]
  change ((∀ i, ((S i).1 : Set Site) ∈ clusters ξ) ∧ Function.Injective (fun i => (S i).1)) ∧
    (∀ i, Auxiliary164.Ex.records (S i).1 (S i).2 ξ) ↔
      ξ ∈ distinctCells Set.univ B ∧ ξ ∈ distinctCells (Set.univ \ (U : Set Site)) C
  have hb (i) : S (Auxiliary170.odd i) = B i := combineParity_odd C B i
  have hc (i) : S (Auxiliary170.even i) = C i := combineParity_even C B i
  constructor
  · rintro ⟨⟨hcl, hinj⟩, hr⟩
    have hB : ξ ∈ distinctCells Set.univ B := ⟨fun i j h => by
      have he := hinj (show (S (Auxiliary170.odd i)).1 = (S (Auxiliary170.odd j)).1 by rw [hb,hb]; exact h)
      exact Fin.ext (by simpa [Auxiliary170.odd] using congrArg Fin.val he),
      fun i => (full _).mpr (by rw [← hb]; exact ⟨hcl (Auxiliary170.odd i), hr (Auxiliary170.odd i)⟩)⟩
    refine ⟨hB, ⟨fun i j h => ?_, fun i => (out hB _).mpr ⟨⟨?_,?_⟩,?_⟩⟩⟩
    · have he := hinj (show (S (Auxiliary170.even i)).1 = (S (Auxiliary170.even j)).1 by rw [hc,hc]; exact h)
      exact Fin.ext (by simpa [Auxiliary170.even] using congrArg Fin.val he)
    · simpa only [hc] using hcl (Auxiliary170.even i)
    · rintro ⟨j,hj⟩
      have he := hinj (show (S (Auxiliary170.odd j)).1 = (S (Auxiliary170.even i)).1 by rw [hb,hc]; exact hj)
      have hv := congrArg Fin.val he
      simp only [Auxiliary170.odd, Auxiliary170.even] at hv
      omega
    · simpa only [hc] using hr (Auxiliary170.even i)
  · rintro ⟨hB,hC⟩
    have hB' (i) := (full _).mp (hB.2 i)
    have hC' (i) := (out hB _).mp (hC.2 i)
    have h (i) : ((S i).1 : Set Site) ∈ clusters ξ ∧ Auxiliary164.Ex.records (S i).1 (S i).2 ξ := by
      obtain ⟨j, rfl | rfl⟩ := both_parities i
      · rw [hc]; exact ⟨(hC' j).1.1, (hC' j).2⟩
      · rw [hb]; exact hB' j
    refine ⟨⟨fun i => (h i).1, ?_⟩, fun i => (h i).2⟩
    intro i j hij
    obtain ⟨i,rfl | rfl⟩ := both_parities i <;> obtain ⟨j,rfl | rfl⟩ := both_parities j
    · exact congrArg Auxiliary170.even (hC.1 (by simpa only [hc] using hij))
    · exact ((hC' i).1.2 ⟨j, by simpa only [hc,hb] using hij.symm⟩).elim
    · exact ((hC' j).1.2 ⟨i, by simpa only [hc,hb] using hij⟩).elim
    · exact congrArg Auxiliary170.odd (hB.1 (by simpa only [hb] using hij))

private lemma oddUnion_combine {k : ℕ} (B C : Fin k → FiniteShape) :
    (ContactGraph.cycle k).oddUnion (fun i => (combineParity k false (C,B) i).1) =
      Auxiliary576.unionShapes (fun i => (B i).1) := by
  ext x
  simp only [ContactGraph.oddUnion, Auxiliary576.unionShapes, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, rfl | rfl⟩ := both_parities i
    · simp [ContactGraph.cycle, Auxiliary170.even] at hi
    · exact ⟨j, by simpa only [combineParity_odd] using hx⟩
  · exact fun ⟨j,hj⟩ => ⟨Auxiliary170.odd j, by simp [ContactGraph.cycle, Auxiliary170.odd],
      by simpa only [combineParity_odd] using hj⟩
private lemma Jo_atom {g : ContactGraph} (S : Fin g.n → FiniteShape) :
    exposureAtom (Auxiliary164.joLaw g) (Auxiliary164.joEta g) S =
      Auxiliary164.Ex.atom g (Set.univ \ (g.oddUnion (fun i => (S i).1) : Set Site)) Set.univ
        (fun i => (S i).1) (fun i => (S i).2) := by
  ext ω
  rw [Auxiliary164.Ex.mem_atom]
  rw [show Auxiliary164.Ex.effective g (Set.univ \ (g.oddUnion (fun i => (S i).1) : Set Site)) Set.univ ω =
      Auxiliary164.joEta g ω (fun i => (S i).1) from by
    funext i
    simp only [Auxiliary164.Ex.effective, Auxiliary164.joEta, cut_all, cut_off]]
  apply and_congr_left
  intro _
  unfold Auxiliary164.Ex.valid
  rw [Auxiliary164.Ex.inj]
  simp only [Auxiliary164.joLaw, ContactGraph.parityClass, Finset.mem_filter, Finset.mem_univ,
    true_and, hit_all, hit_off]
  tauto

private lemma G_le_Jo_of_marked_monotonicity {k : ℕ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {a : Fin (2*k) → ℕ} {r : Fin (2*k)}
    (F : LabelledTest (.cycle k) a) (hF : Auxiliary164.Ex.Internal F) (h1 : ∀ η A ℓ v, F η A ℓ v ≤ 1)
    (hw : ∀ ℓ v B, Monotone fun C => atomWeights L r F ℓ v (combineParity k true (B,C))) :
    exposureG L β (.cycle k) r a F ≤ exposureJo L β (.cycle k) r a F := by
  let g := ContactGraph.cycle k
  let μ := percolationMeasure L β
  have hmG := exposureAtom_measurable (lawG g) (etaG g) Auxiliary576.meas_genuine
    (fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply none)
  have hmJ (S) : MeasurableSet (exposureAtom (Auxiliary164.joLaw g) (Auxiliary164.joEta g) S) := by
    rw [Jo_atom]; exact Auxiliary164.Ex.meas_atom ..
  have hraw : exposureSum L β g r (lawG g) (etaG g) a F ≤
      exposureSum L β g r (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a F := by
    erw [exposure_atoms (L := L) (β := β) _ _ F hF hmG, exposure_atoms (L := L) (β := β) _ _ F hF hmJ]
    refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => ?_
    let D (B : Fin k → FiniteShape) := Set.univ \ (Auxiliary576.unionShapes (fun i => (B i).1) : Set Site)
    have hswap (B C : Fin k → FiniteShape) : combineParity k true (B,C) = combineParity k false (C,B) := by
      funext i
      cases h : (ContactGraph.cycle k).odd i <;> simp [combineParity, h]
    refine compare_layers hb true (fun i => (ℓ (Auxiliary170.even i)).1) D (fun B _ => D B)
      (fun _ _ => le_rfl) (fun B => μ (distinctCells Set.univ B)) _ _ ?_ ?_ _ (hw ℓ v) ?_
    · intro B C
      rw [hswap,genuine_atom,(measurePreserving_eval (fun _ : Option (Fin g.n) => μ) none).measure_preimage
        ((measurable_distinctCells _ _).inter (measurable_distinctCells _ _)).nullMeasurableSet]
      exact independent_halves B C
    · intro B C
      erw [hswap,Jo_atom,Auxiliary164.Ex.atom,Measure.pi_pi,Fintype.prod_option,Auxiliary170.prod_pairs]
      simp only [sides]
      erw [oddUnion_combine,joint_eq_distinctCells]
      have he (i) : (ContactGraph.cycle k).odd (Auxiliary170.even i) = false := by simp [ContactGraph.cycle,Auxiliary170.even]
      have ho (i) : (ContactGraph.cycle k).odd (Auxiliary170.odd i) = true := by simp [ContactGraph.cycle,Auxiliary170.odd]
      simp [he,ho,combineParity_even,μ,D]
    · intro B C h i
      rw [hswap] at h
      simpa only [ContactGraph.cycle, combineParity_even] using (atomWeights_contact F ℓ v h (Auxiliary170.even i)).1
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (Auxiliary164.jo_finite hb g (.inl ⟨k,rfl⟩) r a F h1).ne hraw)
      (Auxiliary164.exposureUnit_nonneg hb g a)

open Auxiliary2976.AlternatingCycleLocalPathTestBound (shA shW exposureSum_reroot)

private lemma shift_oddUnion (g : ContactGraph) (z : Site) (A : Fin g.n → Finset Site) :
    g.oddUnion (shA z A) = (g.oddUnion A).image (· + z) := by
  rw [ContactGraph.oddUnion,ContactGraph.oddUnion,Finset.biUnion_image]
  rfl

private lemma G_Jo_reroot {g : ContactGraph} {a : Fin g.n → ℕ} (r s : Fin g.n)
    (F : LabelledTest g a)
    (hF : ∀ z η A ℓ v, F (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i j => v i j + z) = F η A ℓ v)
    (hFm : ∀ A ℓ v, Measurable fun η => F η A ℓ v)
    (hinc : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) :
    exposureG L β g r a F = exposureG L β g s a F ∧
      exposureJo L β g r a F = exposureJo L β g s a F := by
  have weight_meas (η : EN g → (Fin g.n → Finset Site) → Effective g)
      (hη : ∀ A, Measurable (fun ω => η ω A)) (A) :
      Measurable fun ω => labelledWeight L g a F (η ω A) A := by
    unfold labelledWeight
    exact Measurable.tsum fun ℓ => Measurable.tsum fun v =>
      measurable_const.mul ((hFm A ℓ v).comp (hη A))
  have shift_inj (z : Site) (A : Fin g.n → Finset Site) (i j : Fin g.n) :
      shA z A i = shA z A j ↔ A i = A j :=
    (Finset.image_injective (add_left_injective z)).eq_iff
  have hG (z : Site) (ω : EN g) (A : Fin g.n → Finset Site) :
      lawG g (shW z ω) (shA z A) ↔ lawG g ω A := by
    simp only [lawG,Auxiliary576.genuineLaw,Function.Injective,shift_inj]
    exact and_congr_left fun _ => forall_congr' fun i =>
      Auxiliary2976.AlternatingCycleLocalPathTestBound.mem_clusters_shift _ _ _
  have hJ (z : Site) (ω : EN g) (A : Fin g.n → Finset Site) :
      Auxiliary164.joLaw g (shW z ω) (shA z A) ↔ Auxiliary164.joLaw g ω A := by
    simp only [Auxiliary164.joLaw,shift_inj,shift_oddUnion,shW]
    simp only [shA,Auxiliary2976.AlternatingCycleLocalPathTestBound.mem_clusters_shift,
      Auxiliary2976.AlternatingCycleLocalPathTestBound.mem_clustersOff_shift]
  have hJη (z : Site) (ω : EN g) (A : Fin g.n → Finset Site) :
      Auxiliary164.joEta g (shW z ω) (shA z A) = shW z (Auxiliary164.joEta g ω A) := by
    funext i
    cases h : g.odd i
    · simp only [Auxiliary164.joEta,h,Bool.false_eq_true,ite_false,shW,shift_oddUnion]
      exact Auxiliary2976.AlternatingCycleLocalPathTestBound.closeAt_shift ..
    · simp only [Auxiliary164.joEta,h,ite_true,shW]
  have hmJ (A : Fin g.n → Finset Site) : Measurable fun ω => Auxiliary164.joEta g ω A := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases h : g.odd i
    · simp only [Auxiliary164.joEta,h,Bool.false_eq_true,ite_false]
      exact (measurable_closeAt (g.oddUnion A)).comp (measurable_pi_apply (some i))
    · simpa only [Auxiliary164.joEta,h,ite_true] using (measurable_pi_apply (none : Option (Fin g.n)))
  have h0 := Auxiliary2976.AlternatingCycleLocalPathTestBound.labelledWeight_eq_zero L g a F hinc
  have eG := exposureSum_reroot L β g r s (lawG g) (etaG g) a F hG (fun _ _ _ => rfl) hF
    Auxiliary576.meas_genuine (weight_meas _ (fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply none)) h0
  have eJ := exposureSum_reroot L β g r s (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a F hJ hJη hF
    (Auxiliary1027.measurable_law g) (weight_meas _ hmJ) h0
  exact ⟨congrArg (fun m : ℝ≥0∞ => m.toReal / exposureUnit L β g a) eG,
    congrArg (fun m : ℝ≥0∞ => m.toReal / exposureUnit L β g a) eJ⟩

private lemma union_mono {p q u v : ℝ≥0∞} (hp : p ≤ q) (hq : q ≤ 1) (hu : u ≤ v) (hv : v ≤ 1) :
    p + (1-p)*u ≤ q + (1-q)*v := by
  have hc (x y : ℝ≥0∞) (hx : x ≤ 1) (hy : y ≤ 1) :
      x + (1-x)*y + (1-x)*(1-y) = 1 := by
    rw [add_assoc,←mul_add,add_tsub_cancel_of_le hy,mul_one,add_tsub_cancel_of_le hx]
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))).mp
  calc
    _ ≤ p + (1-p)*u + (1-p)*(1-u) := add_le_add le_rfl
      (mul_le_mul' (tsub_le_tsub_left hp _) (tsub_le_tsub_left hu _))
    _ = 1 := hc p u (hp.trans hq) (hu.trans hv)
    _ = _ := (hc q v hq hv).symm

private abbrev inside (η : Bond → Bool) (A : Finset Site) := Auxiliary457.readState (Auxiliary457.state η A)

private lemma inside_shift (z : Site) (η : Bond → Bool) (A : Finset Site) :
    inside (shiftConfig z η) (A.image (· + z)) = shiftConfig z (inside η A) := by
  funext e'
  obtain ⟨e,rfl⟩ := (bondTranslate z).surjective e'
  rw [shiftConfig_apply_bondTranslate]
  apply Bool.eq_iff_iff.mpr
  rw [Auxiliary457.read_eq,Auxiliary457.read_eq,shiftConfig_apply_bondTranslate]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x hx
    exact (by simpa using h (x+z) (Sym2.mem_map.mpr ⟨x,hx,rfl⟩))
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := Sym2.mem_map.mp hx
    simpa using h y hy

private def readClock {g : ContactGraph} {a : Fin g.n → ℕ}
    (p : Fin d → Fin g.n) (l t : Fin d → Fin g.m) (f : (Fin d → ℕ) → ℝ≥0∞) : LabelledTest g a :=
  fun η A ℓ _ =>
    if ∀ i, (ℓ (t i)).1 ∈ cluster (inside (η (p i)) (A (p i))) (ℓ (l i)).2
    then f (fun i => pivotalDist (inside (η (p i)) (A (p i))) (ℓ (l i)).2 (ℓ (t i)).1)
    else 0

private lemma readClock_mono {g : ContactGraph} {a : Fin g.n → ℕ}
    (p : Fin d → Fin g.n) (l t : Fin d → Fin g.m) {f : (Fin d → ℕ) → ℝ≥0∞} (hf : Antitone f)
    (η η' : Effective g) (A A' : Fin g.n → Finset Site) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a)
    (hle : ∀ i, inside (η (p i)) (A (p i)) ≤ inside (η' (p i)) (A' (p i))) :
    readClock p l t f η A ℓ v ≤ readClock p l t f η' A' ℓ v := by
  unfold readClock
  split_ifs with h h'
  · exact hf fun i => pivotalDist_antitone (hle i) (h i)
  · exact (h' fun i => cluster_mono (hle i) _ (h i)).elim
  · exact zero_le
  · exact le_rfl

private lemma clock_le_raw {g : ContactGraph} {a : Fin g.n → ℕ}
    (p : Fin d → Fin g.n) (l t : Fin d → Fin g.m) {f : (Fin d → ℕ) → ℝ≥0∞} (hf : Antitone f)
    (η : Effective g) (A : Fin g.n → Finset Site) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a) :
    readClock p l t f η A ℓ v ≤ f (fun i => pivotalDist (η (p i)) (ℓ (l i)).2 (ℓ (t i)).1) := by
  unfold readClock
  split_ifs with h
  · exact hf fun i => pivotalDist_antitone (Auxiliary457.read_le (η (p i)) (A (p i))) (h i)
  · exact zero_le

private lemma cutoff_mono {g : ContactGraph} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) {A B : Fin g.n → Finset Site} (h : A ≤ B) :
    cutoffWeight L β g γ A ≤ cutoffWeight L β g γ B := by
  unfold cutoffWeight
  refine Finset.prod_le_prod fun i _ => ?_
  have hv : normalizedVolume L β (A i) ≤ normalizedVolume L β (B i) := by
    simp only [normalizedVolume,Set.encard_coe_eq_coe_finsetCard]
    apply div_le_div_of_nonneg_right _ ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_zetaReal (by simpa using hβ)))
    exact ENNReal.toReal_mono (by simp) (by exact_mod_cast Finset.card_le_card (h i))
  split_ifs with ha hb hb
  · exact le_rfl
  · exact (hb (ha.trans hv)).elim
  · exact zero_le
  · exact le_rfl

private lemma readClock_internal {g : ContactGraph} {a : Fin g.n → ℕ}
    (p : Fin d → Fin g.n) (l t : Fin d → Fin g.m) (f : (Fin d → ℕ) → ℝ≥0∞) :
    Auxiliary164.Ex.Internal (readClock (a := a) p l t f) := by
  intro η η' A ℓ v h
  have he (i) : inside (η (p i)) (A (p i)) = inside (η' (p i)) (A (p i)) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [inside,Auxiliary457.read_eq]
    exact and_congr_left fun hi => by rw [h _ _ hi]
  simp only [readClock,he]

private lemma readClock_measurable {g : ContactGraph} {a : Fin g.n → ℕ}
    (p : Fin d → Fin g.n) (l t : Fin d → Fin g.m) (f : (Fin d → ℕ) → ℝ≥0∞)
    (A : Fin g.n → Finset Site) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a) :
    Measurable (fun η => readClock p l t f η A ℓ v) := by
  have him (i) : Measurable fun η : Effective g => inside (η (p i)) (A (p i)) := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases h : ∀ x ∈ e.1, x ∈ A (p i)
    · have he (η : Effective g) : inside (η (p i)) (A (p i)) e = η (p i) e :=
        Bool.eq_iff_iff.mpr ((Auxiliary457.read_eq _ _ _).trans (and_iff_left h))
      simp_rw [he]
      exact (measurable_pi_apply e).comp (measurable_pi_apply _)
    · have he (η : Effective g) : inside (η (p i)) (A (p i)) e = false := by
        simp [inside,Bool.eq_false_iff,h]
      simp_rw [he]
      exact measurable_const
  apply Measurable.ite ?_ ?_ measurable_const
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (Auxiliary218.measurableSet_mem_cluster' _ _).preimage (him i)
  · exact (measurable_of_countable f).comp (Measurable.of_eval fun i =>
      (Auxiliary107.pivotalDist_measurable _ _).comp (him i))

private lemma readClock_on_cluster {g : ContactGraph} {a : Fin g.n → ℕ}
    (p : Fin d → Fin g.n) (l t : Fin d → Fin g.m) (f : (Fin d → ℕ) → ℝ≥0∞)
    (η : Effective g) (A : Fin g.n → Finset Site) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a)
    (hA : ∀ i, cluster (η (p i)) (ℓ (l i)).2 = (A (p i) : Set Site))
    (hmem : ∀ i, (ℓ (t i)).1 ∈ A (p i)) :
    readClock p l t f η A ℓ v = f (fun i => pivotalDist (η (p i)) (ℓ (l i)).2 (ℓ (t i)).1) := by
  have hpath (i) : (ℓ (t i)).1 ∈ cluster (η (p i)) (ℓ (l i)).2 := hA i ▸ hmem i
  have h' (i) := Auxiliary457.read_path (hA i) (hpath i)
  rw [readClock,ite_eq_left h']
  congr 1
  funext i
  exact le_antisymm (Auxiliary457.read_dist (hA i) (hpath i)) (pivotalDist_antitone (Auxiliary457.read_le (η (p i)) (A (p i))) (h' i))

private lemma G_eq_on_labels {g : ContactGraph} {a : Fin g.n → ℕ} (r : Fin g.n)
    {F H : LabelledTest g a}
    (h : ∀ (ω : Bond → Bool) (A : Fin g.n → Finset Site) ℓ v,
      (∀ i, (A i : Set Site) ∈ clusters ω) →
      (∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) →
      F (fun _ => ω) A ℓ v = H (fun _ => ω) A ℓ v) :
    exposureG L β g r a F = exposureG L β g r a H := by
  unfold exposureG
  congr 1
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro ω
  apply tsum_congr
  intro A
  split_ifs with ha
  · apply congrArg (· / ((A r).card : ℝ≥0∞))
    unfold labelledWeight
    refine tsum_congr fun ℓ => tsum_congr fun v => ?_
    by_cases hc : ∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2
    · rw [h (ω none) A ℓ v ha.1.1 hc]
    · push Not at hc
      obtain ⟨e,he⟩ := hc
      have hn : ¬ ((ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) := fun hh => he hh.1 hh.2
      have hz : (∏ j, if (ℓ j).1 ∈ A (g.ends j).1 ∧ (ℓ j).2 ∈ A (g.ends j).2
          then ENNReal.ofReal (interaction L ((ℓ j).2 - (ℓ j).1)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hn)
      simp only [hz,zero_mul]
  · rfl

private lemma inside_mark_mono {g : ContactGraph} {S T : Fin g.n → FiniteShape} (h : S ≤ T) (i : Fin g.n) :
    inside (Auxiliary164.Ex.readMarks (fun j => (S j).2) i) (S i).1 ≤
      inside (Auxiliary164.Ex.readMarks (fun j => (T j).2) i) (T i).1 := by
  intro e
  apply Bool.le_iff_imp.mpr
  simp only [inside,Auxiliary164.Ex.readMarks,decide_eq_true_eq]
  exact fun ⟨he,hA⟩ => ⟨(h i).2 he, fun x hx => (h i).1 (hA x hx)⟩

private lemma combine_mono {k : ℕ} (odd : Bool) (B : Fin k → FiniteShape) :
    Monotone fun C => combineParity k odd (B,C) := by
  intro C D h i
  simp only [combineParity,Equiv.coe_fn_mk]
  split <;> first | exact le_rfl | exact h _

private lemma cutoff_shift {g : ContactGraph} (γ : ℝ) (z : Site) (A : Fin g.n → Finset Site) :
    cutoffWeight L β g γ (shA z A) = cutoffWeight L β g γ A := by
  simp only [cutoffWeight,normalizedVolume,Set.encard_coe_eq_coe_finsetCard,
    Auxiliary2976.AlternatingCycleLocalPathTestBound.card_shA]

private lemma cutoff_union_atom_mono {L d : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) {a : Fin g.n → ℕ} (r l : Fin g.n) (γ : ℝ)
    (cap : Cap (a l)) (hc : ∀ A v, cap A v ≤ 1)
    (hm : ∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v)
    (p : Fin d → Fin g.n) (i o : Fin d → Fin g.m)
    (f : (Fin d → ℕ) → ℝ≥0∞) (hf : Antitone f) (h1 : ∀ n, f n ≤ 1)
    (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks (g := g) a)
    {S T : Fin g.n → FiniteShape} (h : S ≤ T) (hj : (S r).1 = (T r).1) :
    let capTest : LabelledTest g a := fun _ A _ v => (cap (A l) (v l) : ℝ≥0∞)
    let H := withCutoff L β g a γ (unionTest capTest (readClock p i o f))
    atomWeights L r H ℓ v S ≤ atomWeights L r H ℓ v T := by
  intro capTest H
  apply atomWeights_mono H ℓ v h hj
  intro hv
  refine mul_le_mul' (cutoff_mono hb γ (fun j => (h j).1)) (union_mono ?_ ?_ ?_ ?_)
  · exact ENNReal.coe_le_coe.mpr (hm _ _ _ (h l).1 (hv l))
  · exact ENNReal.coe_le_coe.mpr (hc _ _)
  · exact readClock_mono (g := g) (a := a) p i o hf (Auxiliary164.Ex.readMarks (fun j => (S j).2))
      (Auxiliary164.Ex.readMarks (fun j => (T j).2)) (fun j => (S j).1) (fun j => (T j).1) ℓ v
      (fun j => inside_mark_mono h (p j))
  · exact (clock_le_raw (g := g) (a := a) p i o hf _ _ ℓ v).trans (h1 _)

private lemma joint_cutoff_upper {L k d : ℕ} [NeZero k] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    {a : Fin (2*k) → ℕ} (r l : Fin (2*k)) (hr : (ContactGraph.cycle k).odd r = false)
    (cap : Cap (a l)) (hc : ∀ A v, cap A v ≤ 1)
    (hs : ∀ A v z, cap (z +ᵥ A) (fun j => z + v j) = cap A v)
    (hm : ∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v)
    (p : Fin d → Fin (2*k)) (f : (Fin d → ℕ) → ℝ≥0∞) (hf : Antitone f) (h1 : ∀ n, f n ≤ 1)
    (hfi : exposureSum L β (.cycle k) r (Auxiliary457.alt (.cycle k)) (Auxiliary457.altEff (.cycle k)) a
      (fun _ _ _ _ => 1) < ⊤) :
    let g := ContactGraph.cycle k
    let capTest : LabelledTest g a := fun _ A _ v => (cap (A l) (v l) : ℝ≥0∞)
    let raw : LabelledTest g a := fun η _ ℓ _ => f (fun i =>
      pivotalDist (η (p i)) (ℓ ((finRotate (2*k)).symm (p i))).2 (ℓ (p i)).1)
    let F := withCutoff L β g a γ (unionTest capTest raw)
    exposureG L β g r a F ≤ exposureIe L β g r a F + boundaryError L β g r a γ := by
  intro g capTest raw F
  let u i := (finRotate (2*k)).symm (p i)
  let tested : LabelledTest g a := readClock p u p f
  let J := unionTest capTest tested
  let H := withCutoff L β g a γ J
  let s : Fin (2*k) := Auxiliary170.odd ⟨0, NeZero.pos k⟩
  have hs' : (ContactGraph.cycle k).odd s = true := by simp [s,ContactGraph.cycle,Auxiliary170.odd]
  have hinc (i : Fin g.n) : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i := ⟨i,.inl rfl⟩
  have HG : exposureG L β g r a F = exposureG L β g r a H := by
    apply G_eq_on_labels
    intro ω A ℓ v hA hE
    have hP (i) : cluster ω (ℓ (u i)).2 = (A (p i) : Set Site) := by
      obtain ⟨x,hx⟩ := hA (p i)
      refine (cluster_eq_of_mem (x := x) ?_).trans hx
      rw [hx]
      exact (show finRotate (2*k) (u i) = p i from (finRotate (2*k)).apply_symm_apply _)
        ▸ (hE (u i)).2
    have ht := readClock_on_cluster p u p f (fun _ => ω) A ℓ v hP (fun i => (hE (p i)).1)
    simp only [F,H,withCutoff,J,unionTest,tested,ht,raw,u]
  have hjI : Auxiliary164.Ex.Internal J := by
    intro η η' A ℓ v he
    unfold J unionTest capTest tested
    erw [readClock_internal p u p f η η' A ℓ v he]
  have hHI := Auxiliary164.withCutoff_internal L β g a γ J hjI
  have ht (η A ℓ v) : tested η A ℓ v ≤ raw η A ℓ v := clock_le_raw p u p hf η A ℓ v
  have hv (η A ℓ v) : F η A ℓ v ≤ 1 := by
    have hcap : capTest η A ℓ v ≤ 1 := ENNReal.coe_le_coe.mpr (hc _ _)
    exact mul_le_one' (Auxiliary164.cutoffWeight_le_one ..)
      ((add_le_add le_rfl (mul_le_of_le_one_right' (h1 _))).trans_eq (add_tsub_cancel_of_le hcap))
  have hHF (η A ℓ v) : H η A ℓ v ≤ F η A ℓ v := mul_le_mul_right
    (add_le_add le_rfl (mul_le_mul_right (ht η A ℓ v) _)) _
  have hJ1 (η A ℓ v) : J η A ℓ v ≤ 1 := by
    have hcap : capTest η A ℓ v ≤ 1 := ENNReal.coe_le_coe.mpr (hc _ _)
    exact (add_le_add le_rfl (mul_le_of_le_one_right' ((ht η A ℓ v).trans (h1 _)))).trans_eq
      (add_tsub_cancel_of_le hcap)
  have hHm (A ℓ v) : Measurable fun η => H η A ℓ v := by
    unfold H withCutoff J unionTest capTest tested
    exact measurable_const.mul (measurable_const.add (measurable_const.mul (readClock_measurable p u p f A ℓ v)))
  have hshift (z : Site) (η : Effective g) (A : Fin g.n → Finset Site) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a) :
      H (shW z η) (shA z A) (fun e => ((ℓ e).1+z,(ℓ e).2+z)) (fun i j => v i j+z) = H η A ℓ v := by
    have hc' : cap (shA z A l) (fun j => v l j+z) = cap (A l) (v l) := by
      simpa only [shA,Auxiliary170.image_eq_vadd,add_comm (v l _) z] using hs (A l) (v l) z
    simp only [shA] at hc'
    simp only [H,J,withCutoff,cutoff_shift,unionTest,capTest,hc',tested,readClock,shW,shA,
      inside_shift,add_mem_cluster_shiftConfig_iff,Auxiliary533.pivotal_shift]
  have hmono (j : Fin g.n) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks (g := g) a)
      {S T : Fin g.n → FiniteShape} (h : S ≤ T) (hj : (S j).1 = (T j).1) :
      atomWeights L j H ℓ v S ≤ atomWeights L j H ℓ v T :=
    cutoff_union_atom_mono hb g j l γ cap hc hm p u p f hf h1 ℓ v h hj
  have hGJ : exposureG L β g r a H ≤ exposureJo L β g r a H := by
    have e := G_Jo_reroot (L := L) (β := β) r s H hshift hHm hinc
    rw [e.1,e.2]
    exact G_le_Jo_of_marked_monotonicity hb H hHI (fun η A ℓ v => (hHF _ _ _ _).trans (hv _ _ _ _))
      (fun ℓ v B C D h => hmono s ℓ v (combine_mono true B h) (by simp [combineParity,hs']))
  have hFfin := lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g) a F _ hv) hfi
  have hHfin := lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g) a H F hHF) hFfin
  have hIA := I_le_Ie_of_marked_monotonicity hb H hHI hHfin
    (fun ℓ v B C D h => hmono r ℓ v (combine_mono false B h) (by simp [combineParity,hr]))
  have hAJ : exposureIe L β g r a H ≤ exposureIe L β g r a F :=
    div_le_div_of_nonneg_right (ENNReal.toReal_mono hFfin.ne
      (Auxiliary164.exposure_mono L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g) a H F hHF)) (Auxiliary164.exposureUnit_nonneg hb g a)
  have hgraph : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c) := .inl ⟨k,rfl⟩
  have hj := Auxiliary164.jo_le_tilt_add hb g hgraph r a γ J hJ1 hjI
  rw [← (labelled_parity_exchange L β hb g hgraph r a H hHI).1] at hj
  rw [HG]
  exact hGJ.trans (hj.trans (add_le_add (hIA.trans hAJ) le_rfl))

private lemma stopped_middle :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
      ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let graph := ContactGraph.path 2 false
          let a : Fin 3 → ℕ := ![1, 0, 1]
          ∀ (θ : UnitAddTorus (Fin 6))
            (f : Set (Fin 6 → ℤ) → Set Bond → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0),
            Measurable (fun s : Set (Fin 6 → ℤ) × Set Bond × (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              f s.1 s.2.1 s.2.2.1 s.2.2.2) → (∀ E b x y, f E b x y ≤ 1) →
            let test := fun (η : Bond → Bool) (E : Set (Fin 6 → ℤ)) x y =>
              f E {e : Bond | η e = true ∧ ∀ v ∈ e.1, v ∈ E} x y
            let X := fourierMark θ
            let B := markedBlock L β (fun η E x y => (test η E x y : ℂ))
            let component := fun (part : ℂ → ℝ) =>
              exposureG L β graph (0 : Fin 3) a (fun η A ℓ v =>
                (test (η (1 : Fin 3)) (A (1 : Fin 3)) (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1 : ℝ≥0∞) *
                  ENNReal.ofReal (part (mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ)))
            let genuine := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
              Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
            let err := lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) + (boundaryMass L β).toReal
            Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
              conj (X (cluster ω 0)) * B X (cluster ω 0)) (percolationMeasure L β) ∧
            ‖clusterInner L β X (B X) - genuine‖ ≤ err ∧ err ≤ C₀ * flowLambda L β ^ (3 / 5 : ℝ) := by
  intro δ M c₀ K K' hδ hc₀ hc₁
  have h_ghost_hitting_free_box_limit := @ghost_hitting_free_box_limit_of_inputs
    @ghost_hitting_score_derivative_bound
  have h_ghost_hitting_intensity_comparison := @ghost_hitting_intensity_comparison_of_inputs
    @ghost_hitting_score_derivative_bound @h_ghost_hitting_free_box_limit
  have h_small_seed_stopped_likelihood_bound := @small_seed_stopped_likelihood_bound_of_inputs
    @small_seed_tilted_query_bounds @h_ghost_hitting_intensity_comparison
  have h_small_seed_biased_comparison := @small_seed_biased_comparison_of_inputs
    @h_small_seed_stopped_likelihood_bound
  have h_small_seed_intensity_and_likelihood := @small_seed_intensity_and_likelihood_of_inputs
    @h_small_seed_biased_comparison @h_small_seed_stopped_likelihood_bound
  have h_common_boundary_small_middle_mass := @common_boundary_small_middle_mass_of_inputs
    @h_small_seed_intensity_and_likelihood @beta_difference_on_common_boundary_window
    @stopped_scale_window
  have h_common_boundary_small_rate_overlap := @common_boundary_small_rate_overlap_of_inputs
    @stopped_scale_window
  have h_common_boundary_large_middle_mass := @common_boundary_large_middle_mass_of_inputs
    @common_boundary_middle_cluster_marginal @h_common_boundary_small_rate_overlap
  have h_future_volume_error_norms := @future_volume_error_norms_of_inputs
    @future_volume_terminal_derivative @future_volume_semigroup_mean @future_volume_sprinkling
    @moment_generator
  have h_future_fourier_mark_transport := @future_fourier_mark_transport_of_inputs
    @future_volume_terminal_derivative @phi_time_derivative_rayleigh @future_volume_semigroup_mean
    @phi_bounds
  have h_future_volume_transport := @future_volume_transport_of_inputs @future_volume_semigroup_mean
    @future_volume_sprinkling @future_volume_terminal_derivative @h_future_volume_error_norms
    @h_future_fourier_mark_transport
  have h_common_boundary_shell_contact_rate_comparison := @common_boundary_shell_contact_rate_comparison_of_inputs
    @future_volume_exterior_formula @h_future_volume_transport @beta_difference_on_common_boundary_window
    @stopped_scale_window
  have h_future_volume_square_root_transport := @future_volume_square_root_transport_of_inputs
    @h_future_volume_transport @stopped_scale_window
  have h_common_boundary_shell_future_volume_moment := @common_boundary_shell_future_volume_moment_of_inputs
    @h_small_seed_intensity_and_likelihood @h_future_volume_square_root_transport
    @beta_difference_on_common_boundary_window @h_common_boundary_shell_contact_rate_comparison
    @stopped_scale_window
  have h_common_boundary_dyadic_shell_sum := @common_boundary_dyadic_shell_sum_of_inputs
    @common_boundary_middle_cluster_marginal @h_common_boundary_small_rate_overlap
    @h_common_boundary_shell_contact_rate_comparison @h_common_boundary_shell_future_volume_moment
    @scale_exponent_lower_bound @stopped_scale_window
  have h_common_boundary_mass_bound := @common_boundary_mass_bound_of_inputs
    @h_common_boundary_small_middle_mass @h_common_boundary_large_middle_mass
    @h_common_boundary_dyadic_shell_sum
  obtain ⟨C₁, L₁, hC⟩ := h_common_boundary_mass_bound δ M c₀ K K' hδ hc₀ hc₁
  obtain ⟨_, _, _, _, _, _, _, _, N, hN⟩ :=
    full_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  refine ⟨3 + max 0 C₁, by positivity, max (max N L₁) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hβ hs hT
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hLN : N ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hLb : L₁ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hb := hC L hLb T H β hβ hs hT
  have hq : ∀ E x y, 0 ≤ offDeficit L β E 1 1 x y := fun E x y =>
    ((deficit_positivity hL1 hβ).1 E 1 1 le_rfl le_rfl x y)
  intro graph a θ f hf h1
  have hpc := Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB.PathComparison.pointwise_comparison hL1 hβ hq θ f hf h1
  have hs0 : 0 ≤ entryS0 L := sq_nonneg (entryR L)
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨_, _, _, _, _, hP, _⟩ := (hN L hLN T H).2.2 β hβ hhalf hT
  obtain ⟨hd, hd₁⟩ := Auxiliary242.lambda_le_one hL1 hLc H hβ hs hT
  have hr : flowLambda L β ≤ flowLambda L β ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_one (flowLambda L β)]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have hb' := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (le_max_left 0 C₁) (Real.rpow_nonneg hd.le _))
    (hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 0 C₁)
      (Real.rpow_nonneg hd.le _))))
  refine ⟨hpc.1, hpc.2, ?_⟩
  show lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) + (boundaryMass L β).toReal ≤ _
  rw [add_mul]
  exact add_le_add (hP.2.2.2.2.trans (mul_le_mul_of_nonneg_left hr (by norm_num))) hb'

end
end Z6.Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB
