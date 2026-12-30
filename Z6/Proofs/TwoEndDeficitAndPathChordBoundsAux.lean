module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Foundations.Rerooting
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Concentration.FirstEdge
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.External.YoungConvolution
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux2
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux

/-!
# Two-end deficits and path chord bounds

Resolve the chord weight into the sum over its two positions.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology DiscreteConvolution

namespace Z6.Auxiliary536

abbrev Site536 := Fin 6 → ℤ

private theorem tuple_event_measurable {n : ℕ} [NeZero n] (A : Fin n → Finset Site536) :
    MeasurableSet {ω : Bond → Bool |
      (fun j => (A j : Set Site536)) ∈ cycleTuples n ω (cluster ω 0)} := by
  have hCluster (S : Set Site536) : MeasurableSet {ω : Bond → Bool | S ∈ clusters ω} := by
    rw [show {ω : Bond → Bool | S ∈ clusters ω} = ⋃ x, {ω | cluster ω x = S} by
      ext ω
      simp [clusters]]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x S
  rw [show {ω : Bond → Bool |
      (fun j => (A j : Set Site536)) ∈ cycleTuples n ω (cluster ω 0)} =
      (⋂ j, {ω | (A j : Set Site536) ∈ clusters ω}) ∩
        ({_ω | Function.Injective (fun j => (A j : Set Site536))} ∩
          {ω | cluster ω 0 = (A 0 : Set Site536)}) by
    ext ω
    simp [cycleTuples, eq_comm]]
  exact (MeasurableSet.iInter fun j => hCluster _).inter
    ((MeasurableSet.const _).inter (measurableSet_cluster_eq 0 _))

private theorem path_bracket_sum {ι : Type*} (s : Finset ι) {n : ℕ} [NeZero n]
    (L : ℕ) (β : ℝ≥0) (f : ι → (Fin n → Finset Site536) → ℝ≥0∞) :
    (rootBracket L β fun ω K =>
      ∑' A : {A : Fin n → Finset Site536 //
        (fun j => (A j : Set Site536)) ∈ cycleTuples n ω K},
        ∑ i ∈ s, f i A.val) =
    ∑ i ∈ s, rootBracket L β fun ω K =>
      ∑' A : {A : Fin n → Finset Site536 //
        (fun j => (A j : Set Site536)) ∈ cycleTuples n ω K}, f i A.val := by
  have hMeas (i : ι) : Measurable fun ω : Bond → Bool =>
      (∑' A : {A : Fin n → Finset Site536 //
        (fun j => (A j : Set Site536)) ∈ cycleTuples n ω (cluster ω 0)}, f i A.val) /
        ((cluster ω 0).encard : ℝ≥0∞) := by
    refine Measurable.div ?_ measurable_encard_cluster
    have h (ω : Bond → Bool) :
        (∑' A : {A : Fin n → Finset Site536 //
          (fun j => (A j : Set Site536)) ∈ cycleTuples n ω (cluster ω 0)}, f i A.val) =
        ∑' A : Fin n → Finset Site536,
          if (fun j => (A j : Set Site536)) ∈ cycleTuples n ω (cluster ω 0) then f i A else 0 := by
      exact tsum_subtype {A : Fin n → Finset Site536 |
        (fun j => (A j : Set Site536)) ∈ cycleTuples n ω (cluster ω 0)} (f i)
    simp_rw [h]
    exact Measurable.tsum fun A =>
      Measurable.ite (tuple_event_measurable A) measurable_const measurable_const
  simp only [rootBracket]
  rw [← lintegral_finsetSum s (fun i _ => hMeas i)]
  apply lintegral_congr
  intro ω
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), div_eq_mul_inv, Finset.sum_mul]
  simp only [div_eq_mul_inv]

private theorem sum_chords_le {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0)
    (f : (Fin n → Finset Site536) → ℝ≥0∞) (b : ℝ≥0∞)
    (h : ∀ j l : Fin n, j < l →
      (rootBracket L β fun ω K =>
        ∑' A : {A : Fin n → Finset Site536 //
          (fun j => (A j : Set Site536)) ∈ cycleTuples n ω K},
          f A.val * mergeRate L (A.val j) (A.val l)) ≤ b) :
    (rootBracket L β fun ω K =>
      ∑' A : {A : Fin n → Finset Site536 //
        (fun j => (A j : Set Site536)) ∈ cycleTuples n ω K},
        f A.val * ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·),
          mergeRate L (A.val j) (A.val l)) ≤ (n : ℝ≥0∞) ^ 2 * b := by
  simp only [Finset.mul_sum]
  rw [path_bracket_sum Finset.univ L β
    (fun j A => ∑ l ∈ Finset.univ.filter (j < ·), f A * mergeRate L (A j) (A l))]
  calc
    _ = ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·),
        rootBracket L β (fun ω K =>
          ∑' A : {A : Fin n → Finset Site536 //
            (fun t => (A t : Set Site536)) ∈ cycleTuples n ω K},
            f A.val * mergeRate L (A.val j) (A.val l)) := by
      exact Finset.sum_congr rfl fun j _ =>
        path_bracket_sum _ L β (fun l A => f A * mergeRate L (A j) (A l))
    _ ≤ ∑ _j : Fin n, ∑ _l : Fin n, b := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ _l ∈ Finset.univ.filter (j < ·), b :=
          Finset.sum_le_sum fun l hl => h j l (Finset.mem_filter.mp hl).2
        _ ≤ ∑ _l : Fin n, b := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

noncomputable def labelDeficit (L : ℕ) (β : ℝ≥0) (m : ℕ+)
    (U : Finset Site536) (b c : Site536) : ℝ :=
  ∑' u : Site536, ∑' v : Site536, interaction L (u - b) * interaction L (v - c) *
    offDeficit L β U 1 m u v

private theorem label_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (A F : Finset Site536) :
    ∑' (b : (A : Set Site536)) (c : (F : Set Site536)),
      ENNReal.ofReal (labelDeficit L β m (A ∪ F) b c) =
    ENNReal.ofReal (pathEndDeficit L β A F (A ∪ F) 1 m) := by
  let q := offDeficit L β (A ∪ F) 1 m
  have hq (x y : Site536) : 0 ≤ q x y :=
    Auxiliary47.offDeficit_nonneg hβ _ 1 m le_rfl m.pos _ _
  have hqle (x y : Site536) :
      q x y ≤ (volumeMoment L β 1).toReal * (volumeMoment L β m).toReal :=
    Auxiliary271.offDeficit_le hβ _ 1 m le_rfl m.pos _ _
  have hj (x : Site536) : 0 ≤ interaction L x := Bridge.interaction_nonneg L x
  have hp {a b : Site536 → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
      (hsa : Summable a) (hsb : Summable b) :
      ENNReal.ofReal (∑' x, ∑' y, a x * b y * q x y) =
        ∑' x, ∑' y, ENNReal.ofReal (a x * b y * q x y) := by
    apply Auxiliary533.ofReal_double_tsum _ (fun x y => mul_nonneg (mul_nonneg (ha x) (hb y)) (hq x y))
    have hbound : Summable (fun p : Site536 × Site536 =>
        a p.1 * b p.2 * ((volumeMoment L β 1).toReal * (volumeMoment L β m).toReal)) :=
      (Summable.mul_of_nonneg hsa hsb ha hb).mul_right _
    exact hbound.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (ha p.1) (hb p.2)) (hq p.1 p.2))
      (fun p => mul_le_mul_of_nonneg_left (hqle p.1 p.2) (mul_nonneg (ha p.1) (hb p.2)))
  change (∑' (b : (A : Set Site536)) (c : (F : Set Site536)),
      ENNReal.ofReal (∑' x, ∑' y, interaction L (x - b) * interaction L (y - c) * q x y)) =
      ENNReal.ofReal (∑' x, ∑' y, attachWeight L A x * attachWeight L F y * q x y)
  rw [hp (attachWeight_nonneg L A) (attachWeight_nonneg L F)
    (Auxiliary533.summable_aw L A) (Auxiliary533.summable_aw L F)]
  have hv (b c : Site536) :
      ENNReal.ofReal (∑' x, ∑' y, interaction L (x - b) * interaction L (y - c) * q x y) =
      ∑' x, ∑' y, ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) * q x y) :=
    hp (fun x => hj (x - b)) (fun y => hj (y - c))
      (Auxiliary533.summable_int L b) (Auxiliary533.summable_int L c)
  simp_rw [hv]
  have hfin :
      (∑' (b : (A : Set Site536)) (c : (F : Set Site536)), ∑' x, ∑' y,
        ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) * q x y)) =
      ∑ b ∈ A, ∑ c ∈ F, ∑' x, ∑' y,
        ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) * q x y) := by
    calc
      _ = ∑' b : (A : Set Site536), ∑ c ∈ F, ∑' x, ∑' y,
          ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) * q x y) :=
        tsum_congr fun b => Finset.tsum_subtype' F _
      _ = _ := Finset.tsum_subtype' A (fun b => ∑ c ∈ F, ∑' x, ∑' y,
        ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) * q x y))
  rw [hfin]
  have hterm (x y : Site536) :
      ENNReal.ofReal (attachWeight L A x * attachWeight L F y * q x y) =
      ∑ b ∈ A, ∑ c ∈ F, ENNReal.ofReal
        (interaction L (x - b) * interaction L (y - c) * q x y) := by
    rw [show attachWeight L A x * attachWeight L F y * q x y =
        ∑ b ∈ A, ∑ c ∈ F, interaction L (x - b) * interaction L (y - c) * q x y by
      simp only [attachWeight, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun b _ => ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => mul_nonneg (mul_nonneg (hj _) (hj _)) (hq x y))
    · exact fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hj _) (hj _)) (hq x y)
  simp_rw [hterm, Auxiliary533.tsum_finsum_comm]

private theorem two_contact_sum (L : ℕ) (A F : Set Site536) :
    (∑' (x : Fin 2 → A) (y : Fin 2 → F),
      ∏ j, ENNReal.ofReal (interaction L ((y j : Site536) - (x j : Site536)))) =
      mergeRate L A F ^ 2 := by
  let k (x : A) (y : F) := ENNReal.ofReal (interaction L ((y : Site536) - (x : Site536)))
  change (∑' (x : Fin 2 → A) (y : Fin 2 → F), ∏ j, k (x j) (y j)) =
    (∑' x, ∑' y, k x y) ^ 2
  have hF (x : Fin 2 → A) :
      (∑' y : Fin 2 → F, ∏ j, k (x j) (y j)) =
        (∑' y, k (x 0) y) * (∑' y, k (x 1) y) := by
    calc
      _ = ∑' p : F × F, k (x 0) p.1 * k (x 1) p.2 :=
        ((finTwoArrowEquiv F).symm.tsum_eq _).symm.trans
          (tsum_congr fun p => by simp [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply])
      _ = ∑' y₀ : F, ∑' y₁ : F, k (x 0) y₀ * k (x 1) y₁ :=
        tsum_prod' (f := fun p => k (x 0) p.1 * k (x 1) p.2)
      _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  simp_rw [hF]
  calc
    _ = ∑' p : A × A, (∑' y, k p.1 y) * (∑' y, k p.2 y) :=
      ((finTwoArrowEquiv A).symm.tsum_eq _).symm.trans
        (tsum_congr fun p => by simp [finTwoArrowEquiv_symm_apply])
    _ = ∑' x₀ : A, ∑' x₁ : A, (∑' y, k x₀ y) * (∑' y, k x₁ y) :=
      tsum_prod' (f := fun p => (∑' y, k p.1 y) * (∑' y, k p.2 y))
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]

noncomputable def volumeFactor (L : ℕ) (β : ℝ≥0) (mark : Bool) (A F : Set Site536) : ℝ :=
  if mark then normalizedVolume L β A + normalizedVolume L β F else 1

private theorem volumeFactor_nonneg (L : ℕ) (β : ℝ≥0) (mark : Bool) (A F : Set Site536) :
    0 ≤ volumeFactor L β mark A F := by
  cases mark
  · exact zero_le_one
  · exact add_nonneg (div_nonneg ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      (div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

noncomputable def twoRow (L : ℕ) (A F : Set Site536)
    (f : Site536 → Site536 → (Fin 2 → Site536) → (Fin 2 → Site536) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' (v : A) (w : F) (x : Fin 2 → A) (y : Fin 2 → F),
    (∏ j, ENNReal.ofReal (interaction L ((y j : Site536) - (x j : Site536)))) *
      f v w (fun j => x j) (fun j => y j)

abbrev TwoTest :=
  (Bond → Bool) → Set Site536 → Set Site536 → Site536 → Site536 →
    (Fin 2 → Site536) → (Fin 2 → Site536) → ℝ≥0∞

noncomputable def twoBracket (L : ℕ) (β : ℝ≥0) (f : TwoTest) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' F : {F : Set Site536 // F ∈ clusters ω ∧ F ≠ A}, twoRow L A F (f ω A F)) /
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

noncomputable def pairBracket (L : ℕ) (β : ℝ≥0)
    (f : Set Site536 → Set Site536 → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' F : {F : Set Site536 // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

noncomputable def pairDeficit (L : ℕ) (β : ℝ≥0) (m : ℕ+)
    (A F : Set Site536) : ℝ≥0∞ :=
  ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)

noncomputable def flatEnd (L : ℕ) (β : ℝ≥0) (m : ℕ+)
    (A F : Set Site536) (b c : Site536) : ℝ :=
  finLift (fun A' => finLift (fun F' => labelDeficit L β m (A' ∪ F') b c) F) A /
    ((flowG L β * chiReal L β) ^ 2 * zetaReal L β ^ ((m : ℕ) - 1))

noncomputable def flatWeight (L : ℕ) (β : ℝ≥0) (m : ℕ+) (mark : Bool) : TwoTest :=
  fun _ A F b c _ _ => ENNReal.ofReal (flatEnd L β m A F b c * volumeFactor L β mark A F)

private theorem flat_row {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (m : ℕ+) (mark : Bool) (A F : Finset Site536) :
    twoRow L A F (fun b c _ _ =>
      ENNReal.ofReal (flatEnd L β m A F b c * volumeFactor L β mark A F)) =
    mergeRate L A F ^ 2 * ((A.card : ℕ) : ℝ≥0∞) * ((F.card : ℕ) : ℝ≥0∞) *
      pairDeficit L β m A F * ENNReal.ofReal (volumeFactor L β mark A F) := by
  let D : ℝ := (flowG L β * chiReal L β) ^ 2 * zetaReal L β ^ ((m : ℕ) - 1)
  let W := mergeRate L (A : Set Site536) (F : Set Site536)
  let Q := volumeFactor L β mark A F
  let S := pathEndDeficit L β A F (A ∪ F) 1 m
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 0 < zetaReal L β := lt_of_lt_of_le zero_lt_one (one_le_zetaReal (by simpa using hβ))
  have hD : 0 < D := mul_pos (sq_pos_of_pos (mul_pos hG hχ)) (pow_pos hζ _)
  have ha0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hS : 0 ≤ S := tsum_nonneg fun x => tsum_nonneg fun y =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L F y))
      (Auxiliary47.offDeficit_nonneg hβ _ 1 m le_rfl m.pos x y)
  have hlabels :
      (∑' (b : (A : Set Site536)) (c : (F : Set Site536)),
        ENNReal.ofReal (labelDeficit L β m (A ∪ F) b c / D * Q)) =
      ENNReal.ofReal S / ENNReal.ofReal D * ENNReal.ofReal Q := by
    have hcoef (x : ℝ) :
        ENNReal.ofReal (x / D * Q) =
          ENNReal.ofReal x * (ENNReal.ofReal D)⁻¹ * ENNReal.ofReal Q := by
      rw [ENNReal.ofReal_mul' (volumeFactor_nonneg L β mark A F),
        ENNReal.ofReal_div_of_pos hD, div_eq_mul_inv]
    simp_rw [hcoef, ENNReal.tsum_mul_right]
    rw [label_sum hβ m A F, div_eq_mul_inv]
  have hrow : twoRow L A F (fun b c _ _ =>
      ENNReal.ofReal (flatEnd L β m A F b c * Q)) =
      W ^ 2 * (ENNReal.ofReal S / ENNReal.ofReal D * ENNReal.ofReal Q) := by
    unfold twoRow
    have htest (b c : Site536) :
        flatEnd L β m A F b c = labelDeficit L β m (A ∪ F) b c / D := by
      unfold flatEnd D
      rw [finLift_coe, finLift_coe]
    simp_rw [htest]
    have hrowFactor (b : (A : Set Site536)) (c : (F : Set Site536)) :
        (∑' (x : Fin 2 → (A : Set Site536)) (y : Fin 2 → (F : Set Site536)),
          (∏ j, ENNReal.ofReal (interaction L ((y j : Site536) - (x j : Site536)))) *
            ENNReal.ofReal (labelDeficit L β m (A ∪ F) b c / D * Q)) =
        W ^ 2 * ENNReal.ofReal (labelDeficit L β m (A ∪ F) b c / D * Q) := by
      simp_rw [ENNReal.tsum_mul_right]
      rw [two_contact_sum]
    simp_rw [hrowFactor, ENNReal.tsum_mul_left]
    rw [hlabels]
  change twoRow L A F (fun b c _ _ => ENNReal.ofReal (flatEnd L β m A F b c * Q)) =
    W ^ 2 * (A.card : ℝ≥0∞) * (F.card : ℝ≥0∞) * pairDeficit L β m A F * ENNReal.ofReal Q
  rw [hrow]
  by_cases hA : A.card = 0
  · have hW : W = 0 := by simp [W, Finset.card_eq_zero.mp hA, mergeRate]
    simp [hW]
  by_cases hF : F.card = 0
  · have hW : W = 0 := by simp [W, Finset.card_eq_zero.mp hF, mergeRate]
    simp [hW]
  have ha : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hA
  have hf : (0 : ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero hF
  have hden : D * A.card * F.card =
      (flowG L β * chiReal L β) ^ 2 * A.card * F.card *
        zetaReal L β ^ ((m : ℕ) - 1) := by dsimp [D]; ring
  have hcancel : (A.card : ℝ≥0∞) * (F.card : ℝ≥0∞) * pairDeficit L β m A F =
      ENNReal.ofReal S / ENNReal.ofReal D := by
    have hpd : pairDeficit L β m A F = ENNReal.ofReal (S / (D * A.card * F.card)) := by
      unfold pairDeficit clockPairDeficit
      rw [finLift_coe, finLift_coe, ← hden]
      rfl
    rw [hpd, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (mul_nonneg ha0 hf0)]
    rw [← ENNReal.ofReal_div_of_pos hD]
    congr 1
    field_simp
  rw [show W ^ 2 * (A.card : ℝ≥0∞) * (F.card : ℝ≥0∞) *
      pairDeficit L β m A F * ENNReal.ofReal Q =
      W ^ 2 * ((A.card : ℝ≥0∞) * (F.card : ℝ≥0∞) *
        pairDeficit L β m A F) * ENNReal.ofReal Q by ac_rfl, hcancel, mul_assoc]

private theorem flat_bracket_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (m : ℕ+) (mark : Bool) :
    twoBracket L β (flatWeight L β m mark) =
    pairBracket L β (fun A F =>
      mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β) *
        (pairDeficit L β m A F * ENNReal.ofReal (volumeFactor L β mark A F))) := by
  let g := flowG L β
  let χ := chiReal L β
  let c := ENNReal.ofReal (g * χ)
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hc' : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let integrand (ω : Bond → Bool) (A : Set Site536) :=
    ∑' F : {F : Set Site536 // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F *
        (mergeRate L A F / c *
          (pairDeficit L β m A F * ENNReal.ofReal (volumeFactor L β mark A F)))
  have hraw :
      rootBracket L β (fun ω A => ∑' F : {F : Set Site536 // F ∈ clusters ω ∧ F ≠ A},
        twoRow L A F (flatWeight L β m mark ω A F)) =
      rootBracket L β integrand * c := by
    unfold rootBracket
    rw [← lintegral_mul_const' c _ hc']
    apply lintegral_congr_ae
    filter_upwards [Auxiliary538.ae_all_cluster_finite hβ] with ω hω
    simp only [div_eq_mul_inv]
    rw [mul_right_comm _ _ c]
    congr 1
    unfold integrand
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro F
    have hrow (K Z : Set Site536) (hK : K.Finite) (hZ : Z.Finite) :
        twoRow L K Z (flatWeight L β m mark ω K Z) =
        ((K.encard : ℝ≥0∞) * (Z.encard : ℝ≥0∞) * mergeRate L K Z) *
          (mergeRate L K Z / c * (pairDeficit L β m K Z *
            ENNReal.ofReal (volumeFactor L β mark K Z))) * c := by
      obtain ⟨K', rfl⟩ := hK.exists_finset_coe
      obtain ⟨Z', rfl⟩ := hZ.exists_finset_coe
      unfold flatWeight
      rw [flat_row hβ hG]
      simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv, pow_two]
      calc
        _ = ((K'.card : ℝ≥0∞) * (Z'.card : ℝ≥0∞) * mergeRate L K' Z') *
            (mergeRate L K' Z' * (pairDeficit L β m K' Z' *
              ENNReal.ofReal (volumeFactor L β mark K' Z'))) * (c⁻¹ * c) := by
          rw [ENNReal.inv_mul_cancel hc hc', mul_one]
          ac_rfl
        _ = _ := by ac_rfl
    obtain ⟨x, hx⟩ := F.2.1
    exact hrow _ _ (hω 0) (hx ▸ hω x)
  unfold twoBracket pairBracket
  change _ / ENNReal.ofReal (g ^ 2 * χ ^ 3) = rootBracket L β integrand /
    ENNReal.ofReal (g * χ ^ 2)
  rw [hraw, show g ^ 2 * χ ^ 3 = (g * χ) * (g * χ ^ 2) by ring,
    ENNReal.ofReal_mul (mul_nonneg hG.le hχ.le), div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), ← mul_assoc, mul_assoc _ c,
    ENNReal.mul_inv_cancel hc hc', mul_one]

private theorem two_mono (L : ℕ) (β : ℝ≥0) {f g : TwoTest}
    (h : ∀ ω A F b c x y, f ω A F b c x y ≤ g ω A F b c x y) :
    twoBracket L β f ≤ twoBracket L β g := by
  unfold twoBracket rootBracket
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro ω
  apply ENNReal.div_le_div_right
  apply tsum_le_tsum
  intro F
  unfold twoRow
  exact tsum_le_tsum fun b => tsum_le_tsum fun c => tsum_le_tsum fun x => tsum_le_tsum fun y =>
    mul_le_mul_right (h _ _ _ _ _ _ _) _

private theorem two_scale (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : TwoTest) :
    twoBracket L β (fun ω A F b d x y => c * f ω A F b d x y) = c * twoBracket L β f := by
  have hrow (ω : Bond → Bool) (A F : Set Site536) :
      twoRow L A F (fun b d x y => c * f ω A F b d x y) = c * twoRow L A F (f ω A F) := by
    unfold twoRow
    have hm (a z : ℝ≥0∞) : a * (c * z) = c * (a * z) := mul_left_comm a c z
    simp_rw [hm, ENNReal.tsum_mul_left]
  unfold twoBracket rootBracket
  simp_rw [hrow, ENNReal.tsum_mul_left, mul_div_assoc]
  rw [lintegral_const_mul' c _ hc, mul_div_assoc]

private theorem two_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : TwoTest) (hf : ∀ A F b c x y, Measurable (fun ω => f ω A F b c x y)) :
    twoBracket L β (fun ω A F b c x y => f ω A F b c x y + g ω A F b c x y) =
      twoBracket L β f + twoBracket L β g := by
  let H := fun ω A F => twoRow L A F (f ω A F)
  have hrow (A F : Set Site536) : Measurable (fun ω => H ω A F) :=
    Measurable.tsum fun b => Measurable.tsum fun c => Measurable.tsum fun x =>
      Measurable.tsum fun y => measurable_const.mul (hf A F b c (fun j => x j) (fun j => y j))
  have hmeas : AEMeasurable (fun ω =>
      (∑' F : {F : Set Site536 // F ∈ clusters ω ∧ F ≠ cluster ω 0}, H ω (cluster ω 0) F) /
        ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) := by
    let t := fun ω A F => if F = A then 0 else
      H ω A F / ((A.encard : ℝ≥0∞) * (F.encard : ℝ≥0∞))
    have ht (z : Site536) : AEMeasurable (fun ω => t ω (cluster ω 0) (cluster ω z))
        (percolationMeasure L β) :=
      Auxiliary538.aemeasurable_comp_cluster_two hβ 0 z t fun A F =>
        Measurable.ite (MeasurableSet.const _) measurable_const ((hrow A F).div_const _)
    refine (show AEMeasurable (fun ω => ∑' z : Site536, t ω (cluster ω 0) (cluster ω z))
      (percolationMeasure L β) from AEMeasurable.tsum ht).congr ?_
    filter_upwards [Auxiliary538.ae_all_cluster_finite hβ] with ω hω
    exact Auxiliary538.tsum_sites_ne ω hω _ (H ω (cluster ω 0)) _
  have hsplit (ω : Bond → Bool) (A F : Set Site536) :
      twoRow L A F (fun b c x y => f ω A F b c x y + g ω A F b c x y) =
        H ω A F + twoRow L A F (g ω A F) := by
    simp only [twoRow, H, mul_add, tsum_add]
  unfold twoBracket rootBracket
  simp only [hsplit, tsum_add, ENNReal.add_div]
  rw [lintegral_add_left' hmeas]
  rw [ENNReal.add_div]

noncomputable def endDistance (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool)
    (b c : Site536) (x y : Fin 2 → Site536) : ℝ :=
  ((pivotalDist ω (x 0) b + pivotalDist ω (y 0) c : ℕ) : ℝ) / clockScale L β

noncomputable def pivotalWeight (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+) (mark : Bool) :
    TwoTest :=
  fun ω A F b c x y =>
    ENNReal.ofReal (flatEnd L β m A F b c * (1 + endDistance L β ω b c x y) ^ (n - 2) *
      volumeFactor L β mark A F)

noncomputable def lowPivotal (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+)
    (mark : Bool) (α : ℝ) : TwoTest :=
  fun ω A F b c x y => if endDistance L β ω b c x y ≤ flowLambda L β ^ (-α)
    then pivotalWeight L β n m mark ω A F b c x y else 0

noncomputable def highPivotal (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+)
    (mark : Bool) (α : ℝ) : TwoTest :=
  fun ω A F b c x y => if flowLambda L β ^ (-α) < endDistance L β ω b c x y
    then pivotalWeight L β n m mark ω A F b c x y else 0

private theorem measurable_lowPivotal (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+)
    (mark : Bool) (α : ℝ) (A F : Set Site536) (b c : Site536) (x y : Fin 2 → Site536) :
    Measurable (fun ω => lowPivotal L β n m mark α ω A F b c x y) := by
  have hm : Measurable (fun ω => endDistance L β ω b c x y) := by
    unfold endDistance
    exact ((measurable_of_countable (fun t : ℕ => (t : ℝ))).comp
      ((Auxiliary107.pivotalDist_measurable (x 0) b).add
        (Auxiliary107.pivotalDist_measurable (y 0) c))).div_const _
  exact Measurable.ite (measurableSet_le hm measurable_const)
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_const.add hm).pow_const _)).mul_const _)) measurable_const

private theorem cap_pointwise {L : ℕ} {β : ℝ≥0} (hclk : 0 ≤ clockScale L β)
    (hlam : 0 < flowLambda L β) (hlam1 : flowLambda L β ≤ 1) {α : ℝ} (hα : 0 ≤ α)
    {n : ℕ} {e : ℝ} (ha : α * ((n - 2 : ℕ) : ℝ) ≤ e) (m : ℕ+) (mark : Bool)
    (ω : Bond → Bool) (A F : Set Site536) (b c : Site536) (x y : Fin 2 → Site536) :
    lowPivotal L β n m mark α ω A F b c x y ≤
      ENNReal.ofReal (2 ^ (n - 2) * flowLambda L β ^ (-e)) *
        flatWeight L β m mark ω A F b c x y := by
  let lam := flowLambda L β
  let d := endDistance L β ω b c x y
  have hpow : 1 ≤ lam ^ (-α) := by
    rw [← Real.rpow_zero lam]
    exact Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (neg_nonpos.mpr hα)
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hclk
  unfold lowPivotal
  by_cases hcut : d ≤ lam ^ (-α)
  · rw [ite_eq_left hcut]
    have h : (1 + d) ^ (n - 2) ≤ 2 ^ (n - 2) * lam ^ (-e) := by
      calc
        _ ≤ (2 * lam ^ (-α)) ^ (n - 2) := by
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (n - 2) * lam ^ (-α * ((n - 2 : ℕ) : ℝ)) := by
          rw [mul_pow, Real.rpow_mul hlam.le, Real.rpow_natCast]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)) (by positivity)
    unfold pivotalWeight flatWeight
    rw [show flatEnd L β m A F b c * (1 + d) ^ (n - 2) * volumeFactor L β mark A F =
      (1 + d) ^ (n - 2) * (flatEnd L β m A F b c * volumeFactor L β mark A F) by ring,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  · rw [ite_eq_right hcut]
    exact bot_le

noncomputable def weightedPair (L : ℕ) (β : ℝ≥0) (A F : Set Site536) : ℝ≥0∞ :=
  mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β) *
    (pairDeficit L β 1 A F + pairDeficit L β 2 A F +
      (ENNReal.ofReal (normalizedVolume L β A) + ENNReal.ofReal (normalizedVolume L β F)) *
        pairDeficit L β 1 A F)

private theorem flat_le_pair {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (m : ℕ+) (mark : Bool) (hm : m = 1 ∨ (m = 2 ∧ mark = false)) :
    twoBracket L β (flatWeight L β m mark) ≤ pairBracket L β (weightedPair L β) := by
  rw [flat_bracket_eq hβ hG]
  unfold pairBracket rootBracket
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro ω
  apply ENNReal.div_le_div_right
  apply tsum_le_tsum
  intro F
  apply mul_le_mul_right
  unfold weightedPair
  apply mul_le_mul_right
  rcases hm with rfl | ⟨rfl, rfl⟩
  · cases mark
    · simp only [volumeFactor, Bool.false_eq_true, ite_false, ENNReal.ofReal_one, mul_one]
      exact (le_self_add).trans le_self_add
    · simp only [volumeFactor, ite_true]
      have hn (A : Set Site536) : 0 ≤ normalizedVolume L β A := by
        unfold normalizedVolume zetaReal
        exact div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [ENNReal.ofReal_add (hn _) (hn _), mul_comm]
      exact le_add_self
  · simp only [volumeFactor, Bool.false_eq_true, ite_false, ENNReal.ofReal_one, mul_one]
    exact le_add_self.trans le_self_add

theorem two_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hclk : 0 ≤ clockScale L β)
    (hlam : 0 < flowLambda L β) (hlam1 : flowLambda L β ≤ 1) {α : ℝ} (hα : 0 ≤ α)
    {n : ℕ} {e Cpair Ctail : ℝ} (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctail)
    (ha : α * ((n - 2 : ℕ) : ℝ) ≤ e) {m : ℕ+} {mark : Bool}
    (hm : m = 1 ∨ (m = 2 ∧ mark = false))
    (hpair : pairBracket L β (weightedPair L β) ≤
      ENNReal.ofReal (Cpair * flowLambda L β ^ (1 + 2 * e)))
    (htail : twoBracket L β (highPivotal L β n m mark α) ≤
      ENNReal.ofReal (Ctail * flowLambda L β ^ (1 + e))) :
    twoBracket L β (pivotalWeight L β n m mark) ≤
      ENNReal.ofReal ((2 ^ (n - 2) * Cpair + Ctail) * flowLambda L β ^ (1 + e)) := by
  let lam := flowLambda L β
  let C := ENNReal.ofReal (2 ^ (n - 2) * lam ^ (-e))
  have hsplit : pivotalWeight L β n m mark = fun ω A F b c x y =>
      lowPivotal L β n m mark α ω A F b c x y + highPivotal L β n m mark α ω A F b c x y := by
    funext ω A F b c x y
    unfold lowPivotal highPivotal
    rcases le_or_gt (endDistance L β ω b c x y) (lam ^ (-α)) with hd | hd
    · rw [ite_eq_left hd, ite_eq_right (not_lt_of_ge hd), add_zero]
    · rw [ite_eq_right (not_le_of_gt hd), ite_eq_left hd, zero_add]
  rw [hsplit, two_add hβ _ _ (measurable_lowPivotal L β n m mark α)]
  have hcap : twoBracket L β (lowPivotal L β n m mark α) ≤
      C * ENNReal.ofReal (Cpair * lam ^ (1 + 2 * e)) := by
    have hmono := two_mono L β (cap_pointwise hclk hlam hlam1 hα ha m mark)
    rw [two_scale L β C ENNReal.ofReal_ne_top] at hmono
    exact hmono.trans (mul_le_mul_right ((flat_le_pair hβ hG m mark hm).trans hpair) _)
  refine (add_le_add hcap htail).trans_eq ?_
  have hp : lam ^ (-e) * lam ^ (1 + 2 * e) = lam ^ (1 + e) := by
    rw [← Real.rpow_add hlam]
    congr 1
    ring
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  calc
    _ = (2 ^ (n - 2) * Cpair) * (lam ^ (-e) * lam ^ (1 + 2 * e)) +
        Ctail * lam ^ (1 + e) := by ring
    _ = _ := by rw [hp, add_mul]

noncomputable def chordAt (L : ℕ) (β : ℝ≥0) {n : ℕ} [NeZero n]
    (j l : Fin n) (m : ℕ+) (mark : (Fin n → Finset Site536) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β fun ω K =>
    ∑' A : {A : Fin n → Finset Site536 //
        (fun j => (A j : Set Site536)) ∈ cycleTuples n ω K},
      pathWeight L A.val * mark A.val * mergeRate L (A.val j) (A.val l) *
        ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0)) (pathUnion A.val) 1 m)

noncomputable def chordTotal (L : ℕ) (β : ℝ≥0) {n : ℕ} [NeZero n]
    (m : ℕ+) (mark : (Fin n → Finset Site536) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β fun ω K =>
    ∑' A : {A : Fin n → Finset Site536 //
        (fun j => (A j : Set Site536)) ∈ cycleTuples n ω K},
      pathWeight L A.val * mark A.val *
        ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0)) (pathUnion A.val) 1 m) *
        ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), mergeRate L (A.val j) (A.val l)

theorem chord_total_le {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0) (m : ℕ+)
    (mark : (Fin n → Finset Site536) → ℝ≥0∞) (b : ℝ≥0∞)
    (h : ∀ j l : Fin n, j < l → chordAt L β j l m mark ≤ b) :
    chordTotal L β m mark ≤ (n : ℝ≥0∞) ^ 2 * b := by
  refine sum_chords_le L β (fun A => pathWeight L A * mark A *
    ENNReal.ofReal (pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 m)) b ?_
  intro j l hj
  simpa only [chordAt, mul_right_comm (pathWeight L _ * mark _)] using h j l hj

private theorem conv_three_le (p : Site536 → ℝ≥0∞) (z : Site536) :
    (p ⋆ᵣ₊ (p ⋆ᵣ₊ p)) z ≤ (∑' x, p x ^ (3 / 2 : ℝ)) ^ 2 := by
  let q := p ⋆ᵣ₊ p
  let M := ∑' x, p x ^ (3 / 2 : ℝ)
  have hq : (∑' x, q x ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ M ^ (2 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
    simpa only [q, Auxiliary519.conv_eq_tsum, sub_eq_neg_add, show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] using
      (young_tsum_le (p := 3 / 2) (q := 3 / 2) (r := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) p p)
  have hh := tsum_mul_rpow_three_le (fun x => p x ^ (3 / 2 : ℝ))
    (fun x => q (z - x) ^ (3 : ℝ)) (fun _ => (0 : ℝ≥0∞))
    (α := 2 / 3) (β := 1 / 3) (γ := 0) (by norm_num) (by norm_num)
    le_rfl (by norm_num)
  simp only [ENNReal.rpow_zero, mul_one, ← ENNReal.rpow_mul,
    show (3 / 2 * (2 / 3) : ℝ) = 1 by norm_num, show (3 * (1 / 3) : ℝ) = 1 by norm_num,
    ENNReal.rpow_one] at hh
  have hs : (∑' x, q (z - x) ^ (3 : ℝ)) = ∑' x, q x ^ (3 : ℝ) :=
    (Equiv.subLeft z).tsum_eq (fun x => q x ^ (3 : ℝ))
  rw [hs] at hh
  rw [Auxiliary519.conv_eq_tsum]
  simp only [← sub_eq_neg_add]
  refine hh.trans ((mul_le_mul_right hq _).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num [ENNReal.rpow_two]

private theorem conv_mono (f g f' g' : Site536 → ℝ≥0∞)
    (hf : f ≤ f') (hg : g ≤ g') (z : Site536) : (f ⋆ᵣ₊ g) z ≤ (f' ⋆ᵣ₊ g') z := by
  simp only [Auxiliary519.conv_eq_tsum]
  exact tsum_le_tsum fun x => mul_le_mul' (hf x) (hg _)

private theorem conv_atom_scale (f p : Site536 → ℝ≥0∞) (b : ℝ≥0∞) (z : Site536) :
    (f ⋆ᵣ₊ (fun x => (if x = 0 then 1 else 0) + b * p x)) z =
      f z + b * (f ⋆ᵣ₊ p) z := by
  have hm (a c : ℝ≥0∞) : a * (b * c) = b * (a * c) := mul_left_comm a b c
  simp only [Auxiliary519.conv_eq_tsum, mul_add, tsum_add, hm, ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_eq_single z]
  · simp
  · intro x hx
    rw [ite_eq_right (by rw [← sub_eq_neg_add]; exact sub_ne_zero.mpr (Ne.symm hx)), mul_zero]

theorem deletion_error_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : (β : ℝ) ≤ 2) {M : ℝ} (hM : 0 ≤ M) (hM₁ : M ≤ 1)
    (h : let p := (fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ twoPoint L β
      (∑' x, p x ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal M) :
    let t := twoPoint L β
    let H := ⨆ z, ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ (t ⋆ᵣ₊ (t ⋆ᵣ₊ t))) z
    let U := (⨆ z, ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ ((t ⋆ᵣ₊ t) ⋆ᵣ₊ (t ⋆ᵣ₊ t))) z) / susceptibility L β
    H + 2 * U ≤ ENNReal.ofReal (27 * M ^ (2 / 3 : ℝ)) := by
  intro t H U
  let p := (fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ t
  let x := ENNReal.ofReal M
  let E := x ^ (2 / 3 : ℝ)
  have hx : x ≤ 1 := ENNReal.ofReal_le_one.mpr hM₁
  have hxE : x ≤ E := by
    conv_lhs => rw [← ENNReal.rpow_one x]
    exact ENNReal.rpow_le_rpow_of_exponent_ge hx (by norm_num)
  have hp₁ (z : Site536) : p z ≤ 1 := by
    have hm : (∑' x, ENNReal.ofReal (interaction L x)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
        Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
    change ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ t) z ≤ 1
    rw [Auxiliary519.conv_eq_tsum, ← hm]
    exact tsum_le_tsum fun _ => mul_le_of_le_one_right' (twoPoint_le_one _ _ _)
  have hp (z : Site536) : p z ≤ E := by
    have hh := ENNReal.rpow_le_rpow ((le_tsum (fun x => p x ^ (3 / 2 : ℝ)) z).trans h)
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, ENNReal.rpow_one] at hh
  have hp₂ (z : Site536) : (p ⋆ᵣ₊ p) z ≤ x := by
    rw [Auxiliary519.conv_eq_tsum]
    have hs : ∀ w : Site536, p w ^ 2 ≤ p w ^ (3 / 2 : ℝ) := by
      intro w
      rw [← ENNReal.rpow_two]
      exact ENNReal.rpow_le_rpow_of_exponent_ge (hp₁ w) (by norm_num)
    calc
      _ ≤ ∑' w, 2⁻¹ * (p w ^ 2 + p (-w + z) ^ 2) := by
        refine tsum_le_tsum fun w => ?_
        have hh := Auxiliary257.two_mul_le_sq_add (p w) (p (-w + z))
        calc _ = 2⁻¹ * (2 * (p w * p (-w + z))) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul]
          _ ≤ _ := mul_le_mul_right hh _
      _ = ∑' w, p w ^ 2 := by
        simp only [ENNReal.tsum_mul_left, tsum_add]
        have he := ((Equiv.subLeft z).tsum_eq (fun w => p w ^ 2))
        rw [show (∑' w, p (-w + z) ^ 2) = ∑' w, p w ^ 2 by
          simpa [Equiv.subLeft, sub_eq_add_neg, add_comm] using he]
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul]
      _ ≤ _ := (tsum_le_tsum hs).trans h
  have hp₃ (z : Site536) : (p ⋆ᵣ₊ (p ⋆ᵣ₊ p)) z ≤ E :=
    (conv_three_le p z).trans ((pow_le_pow_left' h 2).trans
      ((by rw [sq]; exact mul_le_of_le_one_right' hx : x ^ 2 ≤ x).trans hxE))
  let atom := fun z : Site536 => if z = 0 then (1 : ℝ≥0∞) else 0
  have ht : t ≤ fun z => atom z + 2 * p z := by
    intro z
    by_cases hz : z = 0
    · exact (twoPoint_le_one L β z).trans (by simp [atom, hz])
    · refine (Auxiliary17.twoPoint_le_firstEdge L β hz).trans ?_
      simp only [atom, hz, ite_false, zero_add, p, Auxiliary519.conv_eq_tsum]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun y => by
        rw [ENNReal.ofReal_mul β.coe_nonneg, mul_assoc, sub_eq_neg_add]
        have hb' : ENNReal.ofReal (β : ℝ) ≤ (2 : ℝ≥0∞) := by
          simpa using ENNReal.ofReal_le_ofReal hb
        exact mul_le_mul_left hb' _
  have hpt (z : Site536) : (p ⋆ᵣ₊ t) z ≤ 3 * E :=
    (conv_mono p t p _ le_rfl ht z).trans (by
      rw [conv_atom_scale]
      calc _ ≤ E + 2 * E := add_le_add (hp z) (mul_le_mul_right ((hp₂ z).trans hxE) _)
      _ = _ := by ring)
  have assoc (f g h : Site536 → ℝ≥0∞) : (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) :=
    funext (Auxiliary519.conv_assoc f g h)
  have hcomm : (t ⋆ᵣ₊ p) = (p ⋆ᵣ₊ t) := by
    funext a
    simp only [Auxiliary519.conv_eq_tsum]
    rw [← (Equiv.subLeft a).tsum_eq]
    simp [Equiv.subLeft, sub_eq_add_neg, mul_comm, add_comm]
  have hH : H ≤ 9 * E := by
    refine iSup_le fun z => ?_
    rw [← assoc, ← assoc]
    refine (conv_mono _ _ _ _ le_rfl ht z).trans ?_
    rw [conv_atom_scale, assoc p t p, hcomm, ← assoc p p t]
    have hz := conv_mono (p ⋆ᵣ₊ p) t (p ⋆ᵣ₊ p) _ le_rfl ht z
    rw [conv_atom_scale, assoc p p p] at hz
    change (p ⋆ᵣ₊ t) z + 2 * ((p ⋆ᵣ₊ p) ⋆ᵣ₊ t) z ≤ 9 * E
    calc
      _ ≤ 3 * E + 2 * (E + 2 * E) :=
        add_le_add (hpt z) (mul_le_mul_right
          (hz.trans (add_le_add ((hp₂ z).trans hxE) (mul_le_mul_right (hp₃ z) _))) _)
      _ = _ := by ring
  have hU : U ≤ 9 * E := by
    have hsup : (⨆ z, ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ ((t ⋆ᵣ₊ t) ⋆ᵣ₊ (t ⋆ᵣ₊ t))) z) ≤
        9 * E * susceptibility L β := by
      refine iSup_le fun z => ?_
      rw [show (fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ ((t ⋆ᵣ₊ t) ⋆ᵣ₊ (t ⋆ᵣ₊ t)) =
          ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ (t ⋆ᵣ₊ (t ⋆ᵣ₊ t))) ⋆ᵣ₊ t by simp only [assoc],
        Auxiliary519.conv_eq_tsum]
      refine (tsum_le_tsum fun w => mul_le_mul_left ((le_iSup (fun z => _) w).trans hH)
        (t (-w + z))).trans_eq ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      simpa [t, sub_eq_neg_add, tsum_twoPoint] using (Equiv.subLeft z).tsum_eq t
    refine (ENNReal.div_le_div_right hsup _).trans_eq ?_
    exact ENNReal.mul_div_cancel_right (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
      (susceptibility_lt_top hβ).ne
  calc
    _ ≤ 9 * E + 2 * (9 * E) := add_le_add hH (mul_le_mul_right hU _)
    _ = _ := by
      rw [show 9 * E + 2 * (9 * E) = 27 * E by ring]
      change 27 * (ENNReal.ofReal M) ^ (2 / 3 : ℝ) = _
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg hM (by norm_num)]
      norm_num

noncomputable def smoothed (L : ℕ) (β : ℝ≥0) : Site536 → ℝ≥0∞ :=
  (fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ twoPoint L β

theorem smoothed_data {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∀ x, smoothed L β x ≤ 1) ∧ (∑' x, smoothed L β x) = susceptibility L β ∧
    ∀ x, (smoothed L β x).toReal =
      chiReal L β * ∑' y, interaction L y * normalizedTwoPoint L β (x - y) := by
  have hj : (∑' x, ENNReal.ofReal (interaction L x)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
      Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · rw [smoothed, Auxiliary519.conv_eq_tsum, ← hj]
    exact tsum_le_tsum fun y => mul_le_of_le_one_right' (twoPoint_le_one L β _)
  · rw [smoothed, Auxiliary519.mass_conv, hj, tsum_twoPoint, one_mul]
  · unfold smoothed normalizedTwoPoint
    rw [Auxiliary519.conv_eq_tsum, ENNReal.tsum_toReal_eq (fun y =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (twoPoint_ne_top L β _))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)]
    simp_rw [sub_eq_neg_add, ← mul_div_assoc, tsum_div_const]
    rw [mul_div_cancel₀ _ hχ.ne']

noncomputable def earlyDeletionError (L : ℕ) (b : ℝ≥0) : ℝ :=
  let J := fun z => ENNReal.ofReal (interaction L z)
  let t := twoPoint L b
  let t₂ := t ⋆ᵣ₊ t
  ((⨆ z, (J ⋆ᵣ₊ (t ⋆ᵣ₊ t₂)) z) +
    2 * ((⨆ z, (J ⋆ᵣ₊ (t₂ ⋆ᵣ₊ t₂)) z) / susceptibility L b)).toReal

noncomputable def weakConstant (C : ℝ) : ℝ :=
  (max 1 C) ^ (3 / 2 : ℝ) * (16 / Real.sqrt continuumC4)

noncomputable def earlyMass (C : ℝ) (L : ℕ) : ℝ :=
  (3 + 6 * weakConstant C) * (entryJ L * entryR L ^ 4)

end Z6.Auxiliary536
