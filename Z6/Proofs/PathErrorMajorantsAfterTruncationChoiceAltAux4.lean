module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux3
public import Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import Z6.Assembly.PathSwitchingCollapseIdentity
public import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
public import Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux
import all Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux

/-!
# Path switching and pivotal truncation for nonnegative tests

Remove bounded seed weights and split the switched measure.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977.PathErrorMajorantsAfterTruncationChoice

noncomputable section

open Auxiliary1100
variable {n L : ℕ} {β : ℝ≥0} [NeZero n]

abbrev Weight (n : ℕ) := Ω → Tuple n → Site → Site → ℝ≥0

def weighted (L : ℕ) (β : ℝ≥0) (w : Weight n) (f : Tuple n → Test) :=
  rootBracket L β fun ω => finLift fun F =>
    ∑' A : {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω F},
      pathWeight L A.val *
        ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
          (w ω A.val b c : ℝ≥0∞) * ct L (pathUnion A.val) b c (f A.val)

def totalPath (L : ℕ) (β : ℝ≥0) (f : Tuple n → ℝ≥0∞) :=
  rootBracket L β fun ω K =>
    ∑' A : {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω K},
      pathWeight L A.val * f A.val

theorem totalPath_mono {f g : Tuple n → ℝ≥0∞} (h : ∀ A, f A ≤ g A) :
    totalPath L β f ≤ totalPath L β g :=
  by
    apply lintegral_mono
    intro ω
    apply ENNReal.div_le_div_right
    exact tsum_le_tsum fun A => mul_le_mul_right (h A.val) _

theorem totalPath_add (L : ℕ) (β : ℝ≥0) (f g : Tuple n → ℝ≥0∞) :
    totalPath L β (fun A => f A + g A) = totalPath L β f + totalPath L β g := by
  unfold totalPath rootBracket
  simp only [mul_add, tsum_add, ENNReal.add_div]
  exact lintegral_add_left ((meas_sum (fun _ A => pathWeight L A * f A)
    (fun _ => measurable_const)).div measurable_encard_cluster) _

theorem totalPath_fin (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Tuple n → ℝ≥0∞) :
    totalPath L β f = rootBracket L β fun ω => finLift fun F =>
      ∑' A : {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω F},
        pathWeight L A.val * f A.val := by
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  have hf : (cluster ω 0).Finite := Set.encard_lt_top_iff.mp
    (ENat.toENNReal_lt_top.mp hω.lt_top)
  obtain ⟨D, hD⟩ := hf.exists_finset_coe
  rw [← hD, finLift_coe]

abbrev contacts (L : ℕ) (f : Tuple n → Test) (A : Tuple n) :=
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ct L (pathUnion A) b c (f A)

theorem weighted_le (hb : (β : ℝ≥0∞) < criticalIntensity L) {w : Weight n}
    (hw : ∀ ω A b c, w ω A b c ≤ 1) (f : Tuple n → Test) :
    weighted L β w f ≤ totalPath L β (contacts L f) := by
  rw [totalPath_fin hb]
  apply lintegral_mono
  intro ω
  apply ENNReal.div_le_div_right
  simp only [finLift]
  split
  · refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    exact mul_le_of_le_one_left' (by simpa only [ENNReal.coe_one] using ENNReal.coe_le_coe.mpr (hw ω A.val b c))
  · exact le_rfl

abbrev LabelsTest := Shape → Test

def splitCost (L : ℕ) (β : ℝ≥0) (n : ℕ) (α : ℝ) (f : LabelsTest) :=
  Auxiliary1304.cap L β n α f + Auxiliary1300.tailSum L β α (n-1) f

def switched (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : Shape → ℝ≥0∞) (f : LabelsTest) :=
  ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
    rootBracket L β (fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, ((pivotalDist ω b c).choose (n-1) : ℝ≥0∞) * m F * f F b c)

omit [NeZero n] in
theorem switched_split (L : ℕ) (β : ℝ≥0) (n : ℕ) (α : ℝ)
    (m : Shape → ℝ≥0∞) (f : LabelsTest) :
    switched L β n m f = splitCost L β n α (fun F b c => m F * f F b c) := by
  let a := ENNReal.ofReal (switchingFactor L β ^ (n-1))
  let u := flowLambda L β ^ (-α) * clockScale L β
  let t (F : Shape) (ω : Ω) := a * ∑ b ∈ F, ∑ c ∈ F,
    if (pivotalDist ω b c : ℝ) ≤ u then
      ((pivotalDist ω b c).choose (n-1) : ℝ≥0∞) * (m F * f F b c) else 0
  have ht (F : Shape) : Measurable (t F) := by
    refine measurable_const.mul (Finset.measurable_sum _ fun b _ =>
      Finset.measurable_sum _ fun c _ => ?_)
    exact (measurable_of_countable (fun j : ℕ => if (j : ℝ) ≤ u then
      (j.choose (n-1) : ℝ≥0∞) * (m F * f F b c) else 0)).comp (Auxiliary631.measurable_pivotalDist b c)
  have hm : Measurable fun ω => finLift (fun F => t F ω) (cluster ω 0) / vol ω :=
    (Auxiliary631.measurable_finLift_cluster t ht).div measurable_encard_cluster
  unfold switched splitCost Auxiliary1304.cap Auxiliary1300.tailSum rootBracket
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  erw [← lintegral_add_left hm]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  simp only [t, vol, finLift]
  split
  · simp only [a, u, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine congrArg (fun x : ℝ≥0∞ => x * (vol ω)⁻¹) ?_
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h : (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β
    · simp only [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero, mul_assoc]
    · simp only [ite_eq_right h, ite_eq_left (lt_of_not_ge h), mul_zero, zero_add, mul_assoc]
  · simp

def labels (f : LabelsTest) (A : Tuple n) :=
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), f (pathUnion A) b c

theorem collapse (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (α : ℝ) {f : LabelsTest} (hf : Invariant f) :
    totalPath L β (labels (n := n) f) ≤ splitCost L β n α f ∧
    ∀ i : Fin n, totalPath L β (fun A => (A i).card * labels f A) ≤
      splitCost L β n α (fun F b c => F.card * f F b c) := by
  have h := (path_switching_collapse_identity L hL β hb₀ hb n).1
    (fun F b c _ => f F b c) ⟨fun _ _ _ => measurable_const, by
      intro F b c ω z
      have he : F.map (Equiv.addLeft z).toEmbedding = F.image (· + z) := by
        rw [Finset.map_eq_image]
        simp [add_comm z]
      rw [he, add_comm z b, add_comm z c]
      exact hf F b c z⟩
  constructor
  · have e := switched_split L β n α (fun _ => 1) f
    simp only [one_mul] at e
    rw [← e]
    simpa only [totalPath, labels, switched, mul_one] using h.1.le
  · intro i
    rw [← switched_split L β n α (fun F => F.card) f]
    simpa only [totalPath, labels, switched, mul_assoc] using h.2 i

abbrev endCost (L : ℕ) (β : ℝ≥0) (m : ℕ+) (A : Tuple n) :=
  ENNReal.ofReal (pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 m)

abbrev baseCost (L : ℕ) (β : ℝ≥0) (m : ℕ+) (g : Shape → Test) (A : Tuple n)
    (x y : Site) :=
  cost L β A (g (pathUnion A) x y) (fun U => offDeficit L β U 1 m x y)

theorem base_row (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (g : Shape → Test) (A : Tuple n) :
    contacts L (baseCost L β m g) A =
      labels (fun F b c => ct L F b c (g F)) A + endCost L β m A * chords L A +
        labels (Auxiliary1300.D L β m) A := by
  let U := pathUnion A
  have he (b c : Site) :
      ct L U b c (baseCost L β m g A) =
        ct L U b c (g U) +
          chords L A * ct L U b c (fun x y => ENNReal.ofReal (offDeficit L β U 1 m x y)) +
          Auxiliary1300.D L β m U b c := by
    rw [← scalar_domain hb]
    unfold baseCost cost
    rw [ct_add, ct_add, ct_mul]
  unfold U at he
  unfold contacts labels endCost
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, end_contact hb]
  rw [mul_comm (chords L A)]

omit [NeZero n] in
theorem wave_le (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space)
    (A : Tuple n) (u v : Site) :
    hcost L β k A u v ≤ baseCost L β 1 (waveRoots L β k) A u v := by
  refine add_le_add (add_le_add le_rfl
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (phase_alt hb _ _ _ k)) _)) ?_
  refine lintegral_mono fun ω => tsum_le_tsum fun B => mul_le_mul_right ?_ _
  unfold finLift
  split
  · exact ENNReal.ofReal_le_ofReal (phase_change hb _ _ _ _ k)
  · exact le_rfl

theorem total_base (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (g : Shape → Test) (mark : Tuple n → ℝ≥0∞) :
    totalPath L β (fun A => mark A * contacts L (baseCost L β m g) A) =
      totalPath L β (fun A => mark A * labels (fun F b c => ct L F b c (g F)) A) +
      Auxiliary536.chordTotal L β m mark +
      totalPath L β (fun A => mark A * labels (Auxiliary1300.D L β m) A) := by
  simp only [base_row hb, mul_add, totalPath_add]
  simp only [totalPath, Auxiliary536.chordTotal, mul_assoc, endCost, chords]

theorem plain_bound (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (g : Shape → Test) (hg : Invariant fun F b c => ct L F b c (g F)) (α : ℝ) :
    totalPath L β (contacts (n := n) L (baseCost L β m g)) ≤
      splitCost L β n α (fun F b c => ct L F b c (g F)) +
      Auxiliary536.chordTotal (n := n) L β m (fun _ => 1) +
      splitCost L β n α (Auxiliary1300.D L β m) := by
  have ht := total_base hb m g (n := n) (fun _ => 1)
  simp only [one_mul] at ht
  rw [ht]
  exact add_le_add (add_le_add (collapse hL hb₀ hb n α hg).1 le_rfl)
    (collapse hL hb₀ hb n α (domain_invariant hb m)).1

def retained (L : ℕ) (β : ℝ≥0) (i : Fin n) (A : Tuple n) :=
  ENNReal.ofReal (gx L β * (A i).card * |contactResidual L β 1 (A i) (otherClustersUnion A i)|) *
    endCost L β 1 A

def retainedPath (L : ℕ) (β : ℝ≥0) (i : Fin n) :=
  rootBracket L β fun ω K =>
    ∑' A : {A : Tuple n // (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
      pathWeight L A.val *
        ENNReal.ofReal (gx L β * (A.val i).card *
          |contactResidual L β 1 (A.val i) (otherClustersUnion A.val i)|) *
        endCost L β 1 A.val

def extraRow (L : ℕ) (β : ℝ≥0) (i : Fin n) (A : Tuple n) :=
  let U := pathUnion A
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), offRate L β U (A i) fun B =>
    ENNReal.ofReal ((B.card : ℝ) * (clockDeficit L β U 1 1 b c -
      clockDeficit L β (U ∪ B) 1 1 b c))

theorem volume_row (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) (A : Tuple n) :
    contacts L (acost L β i) A =
      (A i).card * contacts L (baseCost L β 1 (waveRoots L β 0)) A +
      retained L β i A + extraRow L β i A := by
  let U := pathUnion A
  let a := R L β (otherClustersUnion A i) (A i)
  have he (b c : Site) :
      ct L U b c (acost L β i A) =
        (A i).card * ct L U b c (baseCost L β 1 (waveRoots L β 0) A) +
        ENNReal.ofReal a * ct L U b c (fun x y => ENNReal.ofReal (offDeficit L β U 1 1 x y)) +
        offRate L β U (A i) (fun B => ENNReal.ofReal ((B.card : ℝ) *
          (clockDeficit L β U 1 1 b c - clockDeficit L β (U ∪ B) 1 1 b c))) := by
    rw [← marked_domain hb]
    unfold acost baseCost waveRoots
    rw [ct_add, ct_add, ct_mul]
    have hp (x : ℝ) : ENNReal.ofReal (R L β (otherClustersUnion A i) (A i) * x) =
        ENNReal.ofReal a * ENNReal.ofReal x := ENNReal.ofReal_mul (abs_nonneg _)
    simp only [neg_zero, h_zero hL hb, hp]
    rw [ct_mul]
    rfl
  unfold U at he
  unfold contacts extraRow retained endCost
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, a, first_eq hL hb]
  erw [end_contact hb (A 0) (A (Fin.rev 0)) (pathUnion A) 1]

theorem volume_bound (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) (α : ℝ) :
    totalPath L β (contacts L (acost L β i)) ≤
      splitCost L β n α (fun F b c => F.card * waveTest L β 0 F b c) +
      Auxiliary536.chordTotal L β 1 (fun A => (A i).card) +
      splitCost L β n α (fun F b c => F.card * Auxiliary1300.D L β 1 F b c) +
      retainedPath L β i + Auxiliary1301.actual L β n i := by
  have he : totalPath L β (retained L β i) = retainedPath L β i := by
    simp only [totalPath, retained, retainedPath, mul_assoc]
  have hd : totalPath L β (extraRow L β i) = Auxiliary1301.actual L β n i :=
    totalPath_fin hb _
  have ht : contacts L (acost L β i) = fun A =>
      (A i).card * contacts L (baseCost L β 1 (waveRoots L β 0)) A +
      retained L β i A + extraRow L β i A := funext (volume_row hL hb i)
  rw [ht, totalPath_add, totalPath_add, he, hd, total_base hb]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    ((collapse hL hb₀ hb n α (wave_invariant L β 0)).2 i) le_rfl)
    ((collapse hL hb₀ hb n α (domain_invariant hb 1)).2 i)) le_rfl) le_rfl

theorem wave_bound (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (α : ℝ) :
    totalPath L β (contacts (n := n) L (hcost L β k)) ≤
      splitCost L β n α (waveTest L β k) + Auxiliary536.chordTotal (n := n) L β 1 (fun _ => 1) +
      splitCost L β n α (Auxiliary1300.D L β 1) := by
  refine le_trans (totalPath_mono ?_)
    (plain_bound hL hb₀ hb 1 (waveRoots L β k) (wave_invariant L β k) α)
  exact fun A => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
    ct_mono _ _ _ _ (wave_le hb k A)

theorem moment_bound (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (α : ℝ) :
    totalPath L β (contacts (n := n) L (kcost L β)) ≤
      splitCost L β n α (momentTest L β) + Auxiliary536.chordTotal (n := n) L β 2 (fun _ => 1) +
      splitCost L β n α (Auxiliary1300.D L β 2) :=
  plain_bound hL hb₀ hb 2 (momentRoots L β) (moment_invariant hL hb) α

end
end Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
end Z6
