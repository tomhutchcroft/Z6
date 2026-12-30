module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec2
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
public import Z6.Assembly.ChiBijection
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.GhostPivotalFactorialRecursion
public import Z6.Assembly.ExplorationScore
public import Z6.Assembly.TranscriptScoreMoment
public import Z6.Assembly.ShapeScoreTruncated
public import Z6.Spatial.ShapeScoreUntruncated
public import Z6.Spatial.MarkProfileDerivativeBoundsAux
public import Z6.Evolution.StoppedHistoryAvailability
public import Z6.Evolution.StoppedGrowthLowerBound
public import Z6.Evolution.StoppedReciprocalCoupling
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureVolumeExteriorFormulaAux
public import Z6.Proofs.ShellSeedGrowthLowerBoundAux
public import Z6.Proofs.EarlierClusterAttachmentException
public import Z6.Proofs.PairSmallClusterContactMomentAux
public import Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.SmallSeedBiasedComparison
public import Z6.Proofs.SmallSeedStoppedLikelihoodBound
public import Z6.Proofs.SmallSeedTiltedQueryBounds
public import Z6.Proofs.GhostHittingFreeBoxLimit
public import Z6.Proofs.GhostHittingScoreDerivativeBound
public import Z6.Proofs.GhostHittingIntensityComparison
public import Z6.Proofs.LargeRatePartOfAttachmentShell
public import Z6.Proofs.CommonBoundaryWeightForm
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Proofs.OddFirstPathTailAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation

/-!
# Odd-first path tails

The odd-first mass of the exceptional event on a path is `O(λ^P)`. The event is split by a union
bound into the volume tails, the attachment-rate tails and the contact-rate tails. The first two
are one-position tests, bounded by `PathSumBound` (premise `h_path_sum`), the stopped volume
moments and the δ-free attachment tail `exc_bound`. The contact-rate tails are pair tests, bounded
by `Z6.Aux5Split.pair_sum_bound` (premise `h_pair_sum`) and the pair score tail `tail_bound`. The powers of `G`
are absorbed by `stopped_growth_lower_bound`. The premises
`h_genuine_graph_leaf_sums_and_truncation`, `h_cutoff_cycle_positive_sandwich` and `h_path_iso`
are not used. Helper lemmas are in `Z6.Proofs.OddFirstPathTailAux`.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Aux5Split

open Z6.Auxiliary2113 (GraphIso)

private theorem ptl_exc {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hg1 : flowG L β ≤ 1) {y : ℝ≥0} (hy : y ≤ β) {x : ℝ} (hx : 2 ≤ x)
    (hd : (β:ℝ) - y = x⁻¹ / (flowG L β * chiReal L β)) {j : ℕ} (hj : 1 ≤ j)
    {B R S : ℝ} (hB : 0 < B) (hR : 0 < R) (hS : 0 < S)
    (hv : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (2*j)) ≤
      susceptibility L β * ENNReal.ofReal B)
    (hr : Auxiliary1205.pair L β (fun A C => ENNReal.ofReal (Auxiliary1205.Y L β A C) ^ (2*j)) ≤
      susceptibility L β ^ 2 * ENNReal.ofReal R)
    (hs : ∀ m, m = 1 ∨ m = 2 → ENNReal.ofReal (x^j) * Auxiliary1205.avg L β (Auxiliary1205.big L y β x m) ≤
      susceptibility L β * ENNReal.ofReal S) :
    Auxiliary1205.avg L β (Auxiliary1205.exc L β x j) ≤
      susceptibility L β * ENNReal.ofReal ((B + (S + S) + (R + B)) / flowG L β) := by
  let c := susceptibility L β
  let V (A : Finset (Fin 6 → ℤ)) := ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (2*j)
  have hχ : ENNReal.ofReal (chiReal L β) = c := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have h1 : ENNReal.ofReal (flowG L β) ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hg1
  have hU : Auxiliary1205.pair L β (Auxiliary1205.U L β j) ≤ c^2 * (ENNReal.ofReal R + ENNReal.ofReal B) := by
    unfold Auxiliary1205.U; rw [Auxiliary1205.pair_add, mul_add]
    refine add_le_add hr ((Auxiliary1205.second hL β V (by
      intros; simp only [V, Auxiliary1205.Z, Finset.card_image_of_injective _ (add_left_injective _)])).trans ?_)
    rw [sq, mul_assoc]; exact mul_le_mul_right hv _
  have de := Auxiliary1205.exc_bound hL hb hg hy hx hd j hj
  rw [ENNReal.ofReal_mul hg.le, hχ, mul_add (ENNReal.ofReal (x^j))] at de
  have hd' : ENNReal.ofReal (flowG L β) * (c * Auxiliary1205.avg L β (Auxiliary1205.exc L β x j)) ≤
      c^2 * (ENNReal.ofReal B + (ENNReal.ofReal S + ENNReal.ofReal S) +
        (ENNReal.ofReal R + ENNReal.ofReal B)) := by
    rw [← mul_assoc]
    refine de.trans ?_
    rw [mul_add (c^2), sq c]
    refine add_le_add ?_ (by simpa only [sq] using hU)
    rw [mul_assoc c, mul_add c _ (ENNReal.ofReal S + _), mul_add c (ENNReal.ofReal S)]
    exact mul_le_mul' ((mul_le_mul_left h1 _).trans_eq (one_mul _))
      (add_le_add hv (add_le_add (hs _ (.inl rfl)) (hs _ (.inr rfl))))
  have hQ : ENNReal.ofReal B + (ENNReal.ofReal S + ENNReal.ofReal S) +
      (ENNReal.ofReal R + ENNReal.ofReal B) = ENNReal.ofReal (B + (S + S) + (R + B)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hQ] at hd'
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hct : c ≠ ⊤ := (susceptibility_lt_top hb).ne
  have h2 : Auxiliary1205.avg L β (Auxiliary1205.exc L β x j) * ENNReal.ofReal (flowG L β) ≤
      c * ENNReal.ofReal (B + (S + S) + (R + B)) := by
    rw [← ENNReal.mul_le_mul_iff_right hc0 hct]
    calc c * (Auxiliary1205.avg L β (Auxiliary1205.exc L β x j) * ENNReal.ofReal (flowG L β))
        = ENNReal.ofReal (flowG L β) * (c * Auxiliary1205.avg L β (Auxiliary1205.exc L β x j)) := by ring
      _ ≤ _ := hd'
      _ = c * (c * ENNReal.ofReal (B + (S + S) + (R + B))) := by ring
  rw [ENNReal.ofReal_div_of_pos hg, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hg).ne') (.inl ENNReal.ofReal_ne_top)]
  exact h2

set_option linter.unusedVariables false in
theorem path_tail
    (h_genuine_graph_leaf_sums_and_truncation : ∀ (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j) (connected : ∀ i j, Relation.ReflTransGen (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) (k : ℕ) (hk : 1 ≤ k) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          (∑' y, ENNReal.ofReal (attachWeight L A y) *
            percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (lam ^ γ * zetaReal L β) ≤
              ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
                ENNReal.ofReal (Gχ * lam ^ (-γ) * Z A * attachRate L β 1 A) ∧
          attachMoment L β A k ≤ ENNReal.ofReal (C * Gχ * zetaReal L β ^ k * Z A / flowG L β))
    (h_cutoff_cycle_positive_sandwich : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ) (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c)) (root : Fin g.n) (a : Fin g.n → ℕ),
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let Ie := exposureIe L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      let G := exposureG L β g root a (cut F)
      (Inv F → Ie - (Ie - Iall) - identificationError L β g root a γ ≤ G) ∧
      ((g.odd root = false ∨ Inv F) → G ≤ Ie + boundaryError L β g root a γ) ∧
      (exposureIe L β g root a (cut (fun _ _ _ _ => 1)) -
        exposureIall L β g root a (cut (fun _ _ _ _ => 1)) = deletionError L β g root a γ) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureG L β g root a (cut joint) ≤
          exposureIe L β g root a (cut joint) + boundaryError L β g root a γ)
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_path_sum : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
  ∀ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool),
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    let lam := flowLambda L β
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
    (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) → (∃ i, degree i = 1) →
      ∀ (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞),
        (∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) →
        let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
        exposureSum L β graph root
          (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
            ∀ j ∈ graph.parityClass false,
              (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
          (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
          (withCutoff L β graph a γ fun _ A _ _ => g (A i)) ≤
            ENNReal.ofReal (exposureUnit L β graph a) *
          ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) * moment i g *
            ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0))
    (h_pair_sum : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
  ∀ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool),
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    let lam := flowLambda L β
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
    (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) → (∃ i, degree i = 1) →
      ∀ (k : Fin s) (h : ℝ≥0∞ → ℝ≥0∞), Monotone h →
        let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
        exposureSum L β graph root
          (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
            ∀ j ∈ graph.parityClass false,
              (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
          (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
          (withCutoff L β graph a γ fun _ A _ _ => h (mergeRate L (A (u k)) (A (w k)))) ≤
            ENNReal.ofReal (exposureUnit L β graph a) *
          ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) *
          ((∑' A : Finset (Fin 6 → ℤ),
              percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
              ∑' C : Finset (Fin 6 → ℤ),
                percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
                  ((C.card : ℝ≥0∞) * mergeRate L A C) *
                  (ENNReal.ofReal (Z A ^ ((degree (u k) + a (u k) : ℕ) - (2 : ℤ))) *
                    (if lam ^ γ ≤ Z A then 1 else 0) *
                    ENNReal.ofReal (Z C ^ ((degree (w k) + a (w k) : ℕ) - (2 : ℤ))) *
                    (if lam ^ γ ≤ Z C then 1 else 0) * h (mergeRate L A C))) /
            susceptibility L β ^ 2) *
            ∏ j ∈ Finset.univ \ {u k, w k}, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0))
    (h_path_iso :   ∀ (v s : ℕ) (u w : Fin s → Fin v), 0 < s → (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ odd : Fin v → Bool, (∀ j, odd (u j) ≠ odd (w j)) →
    (∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2) →
    (∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) →
    ∃ (r : ℕ) (c : Bool) (φ : GraphIso (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
      (ContactGraph.path r c)), ∀ i, (ContactGraph.path r c).odd (φ.pos i) = odd i)
    :
    ∀ (v s : ℕ), 0 < s → ∀ (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) → (∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) →
    ∀ (a : Fin v → ℕ), 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
    ∀ (γ P : ℝ), 0 < γ → 0 < P →
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P := by
  intro v s hs u w root loopless connected hleaf a hd hd' γ P hγ hP δ M c₀ K K' hc₀ hc₁
  obtain ⟨p, hp⟩ := exists_nat_ge ((P + ((s:ℝ) + 1) + γ * ((10 + 5 * v : ℕ) : ℝ)) / γ)
  have hp' : P + ((s:ℝ) + 1) + γ * ((10 + 5 * v : ℕ) : ℝ) ≤ γ * p := by
    rw [div_le_iff₀ hγ] at hp; linarith
  let j := p + 8
  have hj : 1 ≤ j := by omega
  obtain ⟨K₁, hK₁, hscore⟩ := Auxiliary1205.pair_score j hj
  obtain ⟨Cs, hCs, hseed⟩ := Auxiliary1205.seed_est M
  obtain ⟨B, hB, Lm, hm⟩ := h_stopped_normalized_volume_moments (4*j+1) δ M c₀ K K' hc₀ hc₁
  obtain ⟨cg, hcg, Lg, hgrowth⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  obtain ⟨_, _, Lt, ht⟩ := stopped_history_availability_of_inputs stopped_reciprocal_coupling
    stopped_growth_lower_bound @chi_bijection 0 le_rfl δ M c₀ K K' hc₀ hc₁
  let η := (max (8*M) 1)^(-(1/γ))
  have hmax : 0 < max (8*M) 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨Lo, ho⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < min 1 η by unfold η; positivity)
  let R := K₁*B*M^(2*j)
  let S := Cs*(1+(8^j)^2*B)
  let W := B+(R+B)+2*(B+(S+S)+(R+B))
  let Bm := max B 1
  let Q1 := B + (S + S) + (R + B)
  let Q2 := Bm + Q1 + W
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) ((even_two_mul j).pow_nonneg M)
  have hS : 0 < S := by unfold S; positivity
  have hQ10 : 0 ≤ Q1 := by unfold Q1; positivity
  have hW0 : 0 ≤ W := by unfold W; positivity
  have hBm : 1 ≤ Bm := le_max_right _ _
  have hQ2 : 0 < Q2 := by unfold Q2; positivity
  refine ⟨((2*v+s : ℕ) : ℝ) * Q2 * Bm^v / cg^(s+1), by have : 0 < 2*v+s := by omega
                                                       positivity,
    1+Lo+Lt+Lg+Lm, fun L hLL T H β hb hsβ hT => ?_⟩
  have hL : 1 ≤ L := by omega
  have hM := H.1.2.2.1
  have hM0 : 0 < M := by linarith only [hM]
  have hh : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hhalf : entryS0 L/2 ≤ flowTime L β := by linarith only [hsβ,Auxiliary269.one_le_entryS0 hL]
  have hBflow := (H.1.2.2.2 _ β.coe_nonneg hh hhalf hT).2.2.2.2
  obtain ⟨hb12,hb2,_⟩ := (ht L (by omega) T H).2 β hb hhalf hT
  have hl := flowLambda_pos hL (show 0 < (β:ℝ) by linarith only [hb12]) hh
  have hg := Auxiliary49.flowG_pos_of_mean_one hb (moment_generator hL hb).2.1
  have hg1 := Auxiliary103.flowG_le_one hL hb hg (moment_generator hL hb).2.1
  obtain ⟨hl1,hlη⟩ := le_min_iff.mp ((Auxiliary269.lambda_le_of_stopped hL H hb hsβ hT).2.trans
    (ho L (by omega) hL))
  obtain ⟨b,hb0,hbβ,hbe⟩ := Auxiliary269.exists_entry_time hL hb hsβ
  let b₀ : ℝ≥0 := ⟨b,by linarith only [hb0]⟩
  have hbc : (b₀:ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_le_ofReal hbβ).trans_lt hh
  have hG := (hgrowth L (by omega) T H b₀ hbc hbe β hb hsβ hT).2.2
  have hglo : cg * flowLambda L β ≤ flowG L β := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hcg.le) hG
    simpa using Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num : (0.287:ℝ) ≤ 1)
  let x := flowLambda L β ^ (-γ)
  have hx : 8*M ≤ x := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hl hlη (neg_nonpos.mpr hγ.le))
    unfold η
    rw [← Real.rpow_mul hmax.le,show -(1/γ)* -γ = 1 by field_simp,Real.rpow_one]
    exact le_max_left _ _
  obtain ⟨hscale,y,hy,hyb,hdiff,hgap⟩ := Auxiliary1205.earlier hL hb hsβ hb12 hg hM hx hBflow
  have hx2 : 2 ≤ x := by linarith only [hx,hM]
  have hx0 : 0 < x := by linarith only [hx2]
  have hx1 : 1 ≤ x := by linarith only [hx2]
  specialize hm L (by omega) T H β hb hsβ hT
  have hv (i : ℕ) (hi : i ≤ 4*j) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^i) ≤
        ENNReal.ofReal B := by
    obtain ⟨_,h₁,h₂⟩ := hm (i+1) (by omega) (by omega)
    exact h₂.trans_le (ENNReal.ofReal_le_ofReal h₁)
  have rate := Auxiliary1205.rate_moment hL hb hg hM0 hK₁ hB hscale j (hscore hL hb12 hb)
    ((hm (j+1) (by omega) (by omega)).2.1)
  have hse (m : ℕ) (hm' : m=1 ∨ m=2) :
      ENNReal.ofReal (x^j) * Auxiliary1205.avg L β (Auxiliary1205.big L y β x m) ≤
        susceptibility L β * ENNReal.ofReal S := by
    refine hseed hL hb hy hyb hb2 hx0 hgap j m hj (by omega) ?_ hB
      (hv _ (by rcases hm' with rfl|rfl <;> omega))
    intro A ha
    have hz := zero_lt_one.trans_le (one_le_zetaReal hh)
    have hc := chiReal_pos hh
    have hgc := mul_pos hg hc
    exact (Auxiliary1007.F_bounds L hb hyb.le m hm' _ _ _ x x⁻¹ _ hz hgc
      hdiff.symm (by positivity) (by field_simp; linarith only [hx2]) hx0.le
      (by field_simp; exact le_rfl) A ha).1
  have hR : 0 < R := by unfold R; positivity
  have hv2 := Auxiliary1205.avg_vol hb (hv (2*j) (by omega))
  have htail := Auxiliary1205.tail_bound hL hb hg hg1 hyb.le hx2 hdiff hj (show p+8=j from rfl) hB hR hS
    hv2 rate hse
  have hexc := ptl_exc hL hb hg hg1 hyb.le hx2 hdiff hj hB hR hS hv2 rate hse
  have hB4 : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ 4) ≤
      susceptibility L β * ENNReal.ofReal Bm :=
    (Auxiliary1205.avg_vol hb (hv 4 (by omega))).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have hBj : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (4 + j)) ≤
      susceptibility L β * ENNReal.ofReal Bm :=
    (Auxiliary1205.avg_vol hb (hv (4 + j) (by omega))).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have hthr : x⁻¹ ≤ flowLambda L β ^ γ := by
    show (flowLambda L β ^ (-γ))⁻¹ ≤ _
    rw [Real.rpow_neg hl.le, inv_inv]
  have hx3 : flowLambda L β ^ (-3 * γ) = (flowLambda L β ^ (-γ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; congr 1; push_cast; ring
  intro graph lam Gχ Z bad event degree odd hbip hdeg
  have hBm0 : 0 < Bm := zero_lt_one.trans_le hBm
  have hdeg1 (i : Fin v) : 1 ≤ degree i := Auxiliary2113.degree_pos hs u w connected i
  have ha4 (i : Fin v) : a i ≤ 4 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hd'
  have he1 (i : Fin v) : (-1 : ℤ) ≤ ((degree i + a i : ℕ) : ℤ) - 2 := by
    have := hdeg1 i; omega
  have he2 (i : Fin v) : ((degree i + a i : ℕ) : ℤ) - 2 ≤ 4 := by
    have := hdeg i; have := ha4 i; omega
  have hmc : 1 ≤ x ^ 5 * Bm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) hBm
  have hcut (i : Fin v) : volumeBiased L β (finLift fun A => ENNReal.ofReal
      (normalizedVolume L β A ^ (((degree i + a i : ℕ) : ℤ) - 2)) *
        (if flowLambda L β ^ γ ≤ normalizedVolume L β A then 1 else 0)) ≤
      ENNReal.ofReal (x ^ 5 * Bm) :=
    Auxiliary2203.ptl_moment_cut hb hx1 hthr (he1 i) (he2 i) hB4
  obtain ⟨hE1, hE2, hE3⟩ := Auxiliary2203.ptl_E p hx1 hg hg1 hBm0.le hQ10 hW0 (le_refl Q2)
  have hEb0 : 0 ≤ x ^ 10 * Q2 / (flowG L β * x ^ p) := by positivity
  let τ := flowG L β ^ (-(s:ℤ)) * (x ^ 10 * Q2 / (flowG L β * x ^ p)) * (x ^ 5 * Bm) ^ v
  have hτ0 : 0 ≤ τ := by positivity
  have hU0 : 0 ≤ exposureUnit L β (graph odd) a := Auxiliary164.exposureUnit_nonneg hb (graph odd) a
  have hterm : ∀ (Mo Pr : ℝ≥0∞) (E : ℝ), E ≤ x ^ 10 * Q2 / (flowG L β * x ^ p) →
      Mo ≤ ENNReal.ofReal E → Pr ≤ ENNReal.ofReal ((x ^ 5 * Bm) ^ v) →
      ENNReal.ofReal (exposureUnit L β (graph odd) a) *
          ENNReal.ofReal (flowG L β ^ (-(s:ℤ))) * Mo * Pr ≤
        ENNReal.ofReal (exposureUnit L β (graph odd) a) * ENNReal.ofReal τ := by
    intro Mo Pr E hE hMo hPr
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal (flowG L β ^ (-(s:ℤ))) * (Mo * Pr)
        ≤ ENNReal.ofReal (flowG L β ^ (-(s:ℤ))) *
            (ENNReal.ofReal (x ^ 10 * Q2 / (flowG L β * x ^ p)) *
              ENNReal.ofReal ((x ^ 5 * Bm) ^ v)) :=
          mul_le_mul_right (mul_le_mul' (hMo.trans (ENNReal.ofReal_le_ofReal hE)) hPr) _
      _ = ENNReal.ofReal τ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          simp only [τ, mul_assoc]
  let ES := fun (F : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
    exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
      (fun _ A _ _ => F A)
  let t1 : Fin v → (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun i A =>
    cutoffWeight L β (graph odd) γ A *
      (if flowLambda L β ^ (-γ) < normalizedVolume L β (A i) then 1 else 0)
  let t2 : Fin v → (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun i A =>
    cutoffWeight L β (graph odd) γ A *
      ((if flowLambda L β ^ γ ≤ normalizedVolume L β (A i) then 1 else 0) *
        (if (flowLambda L β ^ (-γ)) ^ 3 <
          max (attachRate L β 1 (A i)) (attachRate L β 2 (A i)) then 1 else 0))
  let t3 : Fin s → (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun k A =>
    cutoffWeight L β (graph odd) γ A *
      (if ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) <
        mergeRate L (A (u k)) (A (w k)) then 1 else 0)
  let X := ENNReal.ofReal (exposureUnit L β (graph odd) a) * ENNReal.ofReal τ
  have h1 (i : Fin v) : ES (t1 i) ≤ X := by
    have h := h_path_sum L hL β hb v s u w root loopless connected a γ odd hbip hdeg hleaf i
      (fun B => if flowLambda L β ^ (-γ) < normalizedVolume L β B then 1 else 0)
      (fun z B => by
        simp only [Auxiliary1205.normalized_finset, Finset.card_image_of_injective _ (add_left_injective z)])
    refine le_trans (le_of_eq (Auxiliary2203.ptl_es_law L β (graph odd) root _ a _).symm) (le_trans h ?_)
    exact hterm _ _ _ hE1 (Auxiliary2203.ptl_moment_big hb hx1 j (he1 i) (he2 i) hBj)
      (Auxiliary2203.ptl_prod_le _ _ hmc hcut)
  have h2 (i : Fin v) : ES (t2 i) ≤ X := by
    have h := h_path_sum L hL β hb v s u w root loopless connected a γ odd hbip hdeg hleaf i
      (fun B => (if flowLambda L β ^ γ ≤ normalizedVolume L β B then 1 else 0) *
        (if (flowLambda L β ^ (-γ)) ^ 3 <
          max (attachRate L β 1 B) (attachRate L β 2 B) then 1 else 0))
      (fun z B => by
        simp only [Auxiliary1205.normalized_finset, Finset.card_image_of_injective _ (add_left_injective z),
          Auxiliary1205.attachRate_translate])
    refine le_trans (le_of_eq (Auxiliary2203.ptl_es_law L β (graph odd) root _ a _).symm) (le_trans h ?_)
    exact hterm _ _ _ hE2 (Auxiliary2203.ptl_moment_attach hb hx1 hthr hBm0.le
      (div_nonneg hQ10 hg.le) j (he1 i) (he2 i) hBj hexc) (Auxiliary2203.ptl_prod_le _ _ hmc hcut)
  have h3 (k : Fin s) : ES (t3 k) ≤ X := by
    have h := h_pair_sum L hL β hb v s u w root loopless connected a γ odd hbip hdeg hleaf k
      (fun W => if ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) < W
        then 1 else 0)
      (fun W₁ W₂ hW => by
        by_cases hW₁ : ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) < W₁
        · simp [hW₁, hW₁.trans_le hW]
        · simp [hW₁])
    refine le_trans (le_of_eq (Auxiliary2203.ptl_es_law L β (graph odd) root _ a _).symm) (le_trans h ?_)
    exact hterm _ _ _ ((le_of_eq (mul_div_assoc _ _ _).symm).trans hE3)
      (Auxiliary2203.ptl_pair_term hL hb hg hx1 hthr (by positivity) (he1 (u k)) (he2 (u k))
        (he1 (w k)) (he2 (w k)) htail) (Auxiliary2203.ptl_prod_le _ _ hmc hcut)
  have key : exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
      (event odd) ≤ ENNReal.ofReal (exposureUnit L β (graph odd) a) *
        ENNReal.ofReal (((2 * v + s : ℕ) : ℝ) * τ) := by
    calc exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
          (event odd)
        ≤ ES (fun A => (∑ i, t1 i A + ∑ i, t2 i A) + ∑ k, t3 k A) :=
          Auxiliary164.exposure_mono L β (graph odd) root _ _ a _ _
            (fun _ A _ _ => Auxiliary2203.ptl_union u w odd γ hx3 A (b := bad A) id)
      _ = ES (fun A => ∑ i, t1 i A + ∑ i, t2 i A) + ES (fun A => ∑ k, t3 k A) :=
          Auxiliary2203.ptl_es_add L β (graph odd) root a (fun A => ∑ i, t1 i A + ∑ i, t2 i A)
            (fun A => ∑ k, t3 k A)
      _ = (ES (fun A => ∑ i, t1 i A) + ES (fun A => ∑ i, t2 i A)) +
            ES (fun A => ∑ k, t3 k A) := by
          rw [show ES (fun A => ∑ i, t1 i A + ∑ i, t2 i A) =
            ES (fun A => ∑ i, t1 i A) + ES (fun A => ∑ i, t2 i A) from
            Auxiliary2203.ptl_es_add L β (graph odd) root a (fun A => ∑ i, t1 i A) (fun A => ∑ i, t2 i A)]
      _ = (∑ i, ES (t1 i) + ∑ i, ES (t2 i)) + ∑ k, ES (t3 k) := by
          rw [show ES (fun A => ∑ i, t1 i A) = ∑ i, ES (t1 i) from
              Auxiliary2203.ptl_es_sum L β (graph odd) root a Finset.univ t1,
            show ES (fun A => ∑ i, t2 i A) = ∑ i, ES (t2 i) from
              Auxiliary2203.ptl_es_sum L β (graph odd) root a Finset.univ t2,
            show ES (fun A => ∑ k, t3 k A) = ∑ k, ES (t3 k) from
              Auxiliary2203.ptl_es_sum L β (graph odd) root a Finset.univ t3]
      _ ≤ (∑ _i : Fin v, X + ∑ _i : Fin v, X) + ∑ _k : Fin s, X :=
          add_le_add (add_le_add (Finset.sum_le_sum fun i _ => h1 i)
            (Finset.sum_le_sum fun i _ => h2 i)) (Finset.sum_le_sum fun k _ => h3 k)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, X]
          push_cast
          ring
  have hτC : ((2 * v + s : ℕ) : ℝ) * τ ≤
      ((2 * v + s : ℕ) : ℝ) * Q2 * Bm ^ v / cg ^ (s + 1) * lam ^ P := by
    have hab := Auxiliary2203.ptl_absorb (q := 10 + 5 * v) (s := s) hl hl1 hcg hglo hp'
    have hτe : τ = Q2 * Bm ^ v * (x ^ (10 + 5 * v) / (x ^ p * flowG L β ^ (s + 1))) := by
      simp only [τ, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [hτe]
    calc ((2 * v + s : ℕ) : ℝ) * (Q2 * Bm ^ v * (x ^ (10 + 5 * v) / (x ^ p * flowG L β ^ (s + 1))))
        ≤ ((2 * v + s : ℕ) : ℝ) * (Q2 * Bm ^ v * (flowLambda L β ^ P / cg ^ (s + 1))) := by
          gcongr
      _ = _ := by ring
  show (exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
      (event odd)).toReal / exposureUnit L β (graph odd) a ≤ _
  rcases hU0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ hpos]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (key.trans_eq (ENNReal.ofReal_mul hU0).symm)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    calc _ ≤ _ := h
      _ ≤ exposureUnit L β (graph odd) a *
          (((2 * v + s : ℕ) : ℝ) * Q2 * Bm ^ v / cg ^ (s + 1) * lam ^ P) := by gcongr
      _ = _ := by ring

end Aux5Split
end Z6
