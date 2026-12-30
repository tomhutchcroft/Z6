module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import all Z6.Proofs.PathDeficitsLeClosingCycle
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Assembly.PathContactPivotalSubsetBijection
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4

/-!
# Closing and switching a marked path

The common-cluster bound closes the path into a cycle. Rerooting at the retained mark lets the
switching identity sum over decompositions of the complementary cluster. The scalar pivotal cutoff
then gives the volume-weighted pair test.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1302

open Auxiliary536 (twoBracket pairBracket twoRow TwoTest)
open Auxiliary574 (Site Cfg Shape)

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def weight (L : ℕ) (β : ℝ≥0) (n : ℕ) (ω : Cfg) (y : Fin 2 → Site) :=
  (ENNReal.ofReal (clockScale L β ^ (n - 1)))⁻¹ *
    ((pivotalDist ω (y 0) (y 1)).choose (n - 1) : ℝ≥0∞)

private noncomputable def test (L : ℕ) (β : ℝ≥0) (A F : Set Site) :=
  ENNReal.ofReal (normalizedVolume L β F) *
    (finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A +
      finLift (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β 1 A' F')) F) A)

private noncomputable def Y (L : ℕ) (β : ℝ≥0) (A F : Set Site) :=
  mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)

private noncomputable def cap (L : ℕ) (β : ℝ≥0) (n : ℕ) (α : ℝ) :=
  ENNReal.ofReal (flowLambda L β ^ (-((n - 1 : ℕ) : ℝ) * α))

private noncomputable def totalTest (L : ℕ) (β : ℝ≥0) (n : ℕ) : TwoTest :=
  fun ω A F _ _ _ y => weight L β n ω y * test L β A F

private noncomputable def cappedTest (L : ℕ) (β : ℝ≥0) (n : ℕ) (α : ℝ) : TwoTest :=
  fun ω A F _ _ _ y =>
    if (pivotalDist ω (y 0) (y 1) : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β
    then weight L β n ω y * test L β A F else 0

private theorem bracket_mono (f g : Cfg → Set Site → ℝ≥0∞)
    (h : ∀ ω A, f ω A ≤ g ω A) : rootBracket L β f ≤ rootBracket L β g := by
  exact lintegral_mono fun ω => ENNReal.div_le_div_right (h ω _) _

private theorem bracket_mul (f : Cfg → Set Site → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    rootBracket L β (fun ω A => c * f ω A) = c * rootBracket L β f := by
  unfold rootBracket
  simp only [div_eq_mul_inv, mul_assoc]
  exact lintegral_const_mul' c _ hc

private theorem markedClosing_choose_cap {s t α : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p k : ℕ) (hp : (p : ℝ) ≤ t ^ (-α) * s) :
    (ENNReal.ofReal (s ^ k))⁻¹ * (p.choose k : ℝ≥0∞) ≤
      ENNReal.ofReal (t ^ (-(k : ℝ) * α)) := by
  rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (pow_pos hs k)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hs k)]
  calc
    (p.choose k : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow p k
    _ ≤ (t ^ (-α) * s) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hp k
    _ = t ^ (-(k : ℝ) * α) * s ^ k := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-α)) k, ← Real.rpow_mul ht.le]
      congr 2
      ring

private theorem two_constant {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : TwoTest) :
    twoBracket L β (fun ω A F b w x y => c * f ω A F b w x y) =
      c * twoBracket L β f := by
  unfold twoBracket twoRow
  simp_rw [mul_left_comm _ c, ENNReal.tsum_mul_left, bracket_mul _ hc,
    div_eq_mul_inv, mul_assoc]

private theorem two_is_pair (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (f : Set Site → Set Site → ℝ≥0∞) :
    twoBracket L β (fun _ A F _ _ _ _ => f A F) =
      pairBracket L β (fun A F => Y L β A F * f A F) := by
  let c := ENNReal.ofReal (flowG L β * chiReal L β)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr (A F : Set Site) :
      twoRow L A F (fun _ _ _ _ => f A F) =
        c * ((A.encard : ℝ≥0∞) * (F.encard : ℝ≥0∞) * mergeRate L A F *
          (Y L β A F * f A F)) := by
    unfold twoRow Y
    simp only [ENNReal.tsum_mul_right, Auxiliary536.two_contact_sum, ENNReal.tsum_const,
      ENat.card_coe_set_eq, pow_two, div_eq_mul_inv]
    change _ = c * (_ * (_ * c⁻¹ * _))
    conv_rhs => rw [show c * (_ * (_ * c⁻¹ * _)) =
        (c * c⁻¹) * ((A.encard : ℝ≥0∞) * (F.encard : ℝ≥0∞) * mergeRate L A F *
          (mergeRate L A F * f A F)) by ac_rfl]
    rw [ENNReal.mul_inv_cancel hc hct, one_mul]
    ac_rfl
  unfold twoBracket pairBracket
  simp_rw [hr, ENNReal.tsum_mul_left, bracket_mul _ hct]
  rw [show flowG L β ^ 2 * chiReal L β ^ 3 =
        (flowG L β * chiReal L β) * (flowG L β * chiReal L β ^ 2) by ring,
    ENNReal.ofReal_mul (mul_nonneg hG.le hχ.le)]
  let b := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ 2))).ne'
  have hi : (c * b)⁻¹ = c⁻¹ * b⁻¹ := ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr hb)
  change (c * _) / (c * b) = _ / b
  rw [div_eq_mul_inv, div_eq_mul_inv, hi]
  rw [show ∀ a : ℝ≥0∞, (c * a) * (c⁻¹ * b⁻¹) = (c * c⁻¹) * (a * b⁻¹) by
    intro a; ac_rfl, ENNReal.mul_inv_cancel hc hct, one_mul]

private theorem cutoff (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hs : 0 < clockScale L β)
    (ht : 0 < flowLambda L β) (n : ℕ) (α : ℝ) :
    twoBracket L β (cappedTest L β n α) ≤
      cap L β n α * pairBracket L β (fun A F => Y L β A F * test L β A F) := by
  rw [← two_is_pair hG hχ, ← two_constant (c := cap L β n α) ENNReal.ofReal_ne_top
    (fun _ A F _ _ _ _ => test L β A F)]
  unfold twoBracket
  refine ENNReal.div_le_div_right (bracket_mono _ _ fun ω A => tsum_le_tsum fun F => ?_) _
  unfold twoRow
  refine tsum_le_tsum fun v => tsum_le_tsum fun w => tsum_le_tsum fun x =>
    tsum_le_tsum fun y => mul_le_mul_right ?_ _
  unfold cappedTest
  split
  · exact mul_le_mul_left (markedClosing_choose_cap hs ht _ _ ‹_›) _
  · exact zero_le

open Auxiliary574 (anchored rootFactor tupleEvent shapes)

private abbrev MomentBound (L : ℕ) (β : ℝ≥0) :=
  ∀ (U : Shape) (u v : Site),
    let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
      ((clusterOff U ω u).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β
    0 ≤ offDeficit L β U 1 1 u v ∧ offDeficit L β U 1 1 u v ≤ common.toReal

private theorem deficit_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hdef : MomentBound L β) (U A D : Shape) :
    ENNReal.ofReal (pathEndDeficit L β A D U 1 1) ≤
      ∑' B, Auxiliary574.q L β U B * (mergeRate L A B * mergeRate L D B * (B.card : ℝ≥0∞) ^ 2) := by
  rw [← Auxiliary574.contract]
  change ENNReal.ofReal (∑' u, ∑' v, Auxiliary574.ends L A D u v * offDeficit L β U 1 1 u v) ≤ _
  refine (Auxiliary710.ofReal_tsum_le_tsum_ofReal _ (fun u => tsum_nonneg fun v =>
    mul_nonneg (Auxiliary574.ends_nn _ _ _ _ _) (hdef U u v).1)).trans ?_
  refine tsum_le_tsum fun u => ?_
  refine (Auxiliary710.ofReal_tsum_le_tsum_ofReal _ (fun v =>
    mul_nonneg (Auxiliary574.ends_nn _ _ _ _ _) (hdef U u v).1)).trans ?_
  refine tsum_le_tsum fun v => ?_
  rw [ENNReal.ofReal_mul (Auxiliary574.ends_nn _ _ _ _ _)]
  refine mul_le_mul_right ?_ _
  let t (S : Set Site) := if v ∈ S then (S.encard : ℝ≥0∞) ^ 2 else 0
  have he : Auxiliary574.exterior L β U (fun B => (B.card : ℝ≥0∞) ^ 2) u v =
      ∫⁻ ω, t (clusterOff U ω u) ∂percolationMeasure L β := by
    rw [← Auxiliary574.q_sum hb U u t (by simp [t])]
    exact tsum_congr fun B => by
      simp only [t, Finset.mem_coe, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe]
  rw [he]
  have hι := lintegral_indicator (μ := percolationMeasure L β)
    (Auxiliary257.measurableSet_mem_clusterOff U u v)
    (fun ω => ((clusterOff U ω u).encard : ℝ≥0∞) ^ 2)
  exact (ENNReal.ofReal_le_ofReal (hdef U u v).2).trans
    (ENNReal.ofReal_toReal_le.trans_eq hι.symm)

private theorem anchored_fin {n : ℕ} [NeZero n] (f : (Fin n → Shape) → ℝ≥0∞) :
    (rootBracket L β fun ω K =>
      ∑' A : {A : Fin n → Shape // shapes A ∈ cycleTuples n ω K}, f A.val) =
      anchored L β 0 f := by
  classical
  let E (A : Fin n → Shape) := tupleEvent A
  have hm (A : Fin n → Shape) :
      Measurable ((E A).indicator (fun _ => f A * rootFactor 0 (A 0))) :=
    measurable_const.indicator (Auxiliary574.tupleEvent_meas A)
  unfold rootBracket anchored
  calc
    _ = ∫⁻ ω, ∑' A : Fin n → Shape, (E A).indicator
        (fun _ => f A * rootFactor 0 (A 0)) ω ∂percolationMeasure L β := by
      apply lintegral_congr
      intro ω
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine (tsum_subtype {A : Fin n → Shape | shapes A ∈ cycleTuples n ω (cluster ω 0)}
        (fun A => f A * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)).trans ?_
      refine tsum_congr fun A => ?_
      have hv : ω ∈ E A ↔ ω ∈ Auxiliary556.valid A := by
        change (_ ∧ _) ↔ (_ ∧ _)
        exact and_comm
      have he : A ∈ {A | shapes A ∈ cycleTuples n ω (cluster ω 0)} ↔
          ω ∈ E A ∧ (0 : Site) ∈ A 0 := by
        constructor
        · rintro ⟨hc, hi, hz⟩
          change (A 0 : Set Site) = cluster ω 0 at hz
          exact ⟨⟨hc, fun _ _ h => hi (congrArg (fun B : Shape => (B : Set Site)) h)⟩,
            show (0 : Site) ∈ (A 0 : Set Site) from hz.symm ▸ mem_cluster_self ω 0⟩
        · rintro ⟨hA, hz⟩
          exact ⟨hA.1, Finset.coe_injective.comp hA.2, Auxiliary556.component ((hv.mp hA).2 0) hz⟩
      by_cases hA : ω ∈ E A
      · by_cases hz : (0 : Site) ∈ A 0
        · rw [indicator_of_mem (he.mpr ⟨hA, hz⟩), indicator_of_mem hA,
            ← Auxiliary556.component ((hv.mp hA).2 0) hz, rootFactor,
            indicator_of_mem (show (0 : Site) ∈ (A 0 : Set Site) from hz)]
          simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
        · simp [he, hA, rootFactor, hz]
      · simp [he, hA]
    _ = _ := by
      rw [lintegral_tsum fun A => (hm A).aemeasurable]
      exact tsum_congr fun A => by
        rw [lintegral_indicator_const (Auxiliary574.tupleEvent_meas A)]
        ac_rfl

private abbrev LossSummable (L : ℕ) (β : ℝ≥0) :=
  ∀ (A C : Shape), Summable (fun x => attachWeight L A x *
    ((offMoment L β A 1 x).toReal - (offMoment L β (A ∪ C) 1 x).toReal))

private theorem residual_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hL : 1 ≤ L) (hsum : LossSummable L β)
    (A C F : Shape) (hCF : C ⊆ F) :
    ENNReal.ofReal |contactResidual L β 1 A C| ≤
      ENNReal.ofReal |attachRate L β 1 A - 1| + ENNReal.ofReal (contactLoss L β 1 A F) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hnon (B : Shape) : 0 ≤ contactLoss L β 1 A B := by
    unfold contactLoss
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact div_nonneg (Auxiliary227.contactLossNum_nonneg hb A B) (by positivity)
  have hmono : contactLoss L β 1 A C ≤ contactLoss L β 1 A F := by
    unfold contactLoss
    simp only [Nat.sub_self, pow_zero, mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Summable.tsum_le_tsum ?_ (hsum A C) (hsum A F)
    intro x
    apply mul_le_mul_of_nonneg_left _ (Auxiliary227.attachWeight_nonneg _ _ _)
    refine sub_le_sub_left (ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hb _ _ _).ne ?_) _
    exact Auxiliary227.offMoment_anti (Finset.union_subset_union (Finset.Subset.refl A) hCF) 1 x
  rw [contactResidual, Auxiliary154.attach_mean hL hb, ← ENNReal.ofReal_add (abs_nonneg _) (hnon F)]
  exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add_right
    ((abs_of_nonneg (hnon C)).trans_le hmono) _))

private noncomputable def massTest (L : ℕ) (β : ℝ≥0) (A F : Shape) :=
  (A.card : ℝ≥0∞) * (F.card : ℝ≥0∞) * test L β A F

private theorem massTest_image (z : Site) (A F : Shape) :
    massTest L β (A.image (· + z)) (F.image (· + z)) = massTest L β A F := by
  unfold massTest test
  simp only [finLift_coe, Auxiliary150.attach_one_shift, Auxiliary227.contactLoss_image, normalizedVolume,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    Finset.card_image_of_injective _ (add_left_injective z)]

private noncomputable def cycleTest (L : ℕ) (β : ℝ≥0) {m : ℕ}
    (j : Fin m) (A : Fin m → Shape) :=
  cycleWeight L (shapes A) * massTest L β (A j) (otherClustersUnion A j)

private theorem cycleTest_shift {m : ℕ} (j : Fin m) (z : Site) (A : Fin m → Shape) :
    cycleTest L β j (Auxiliary574.move z A) = cycleTest L β j A := by
  unfold cycleTest
  rw [Auxiliary574.cycle_move]
  have h (k : Fin m) : Auxiliary574.move z A k = (A k).image (· + z) := by
    change (A k).map (Equiv.addRight z).toEmbedding = _
    rw [Finset.map_eq_image]
    rfl
  have hF : otherClustersUnion (Auxiliary574.move z A) j = (otherClustersUnion A j).image (· + z) := by
    unfold otherClustersUnion
    rw [Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun k _ => h k
  rw [h, hF, massTest_image]

private theorem anchored_mono {m : ℕ} (j : Fin m) (f g : (Fin m → Shape) → ℝ≥0∞)
    (h : ∀ A, f A ≤ g A) : anchored L β j f ≤ anchored L β j g :=
  tsum_le_tsum fun A => mul_le_mul_left (mul_le_mul_right (h A) _) _

private theorem anchored_mul {m : ℕ} (j : Fin m) (c : ℝ≥0∞) (f : (Fin m → Shape) → ℝ≥0∞) :
    anchored L β j (fun A => c * f A) = c * anchored L β j f := by
  rw [anchored, anchored, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun A => by ac_rfl

private noncomputable def marked (L : ℕ) (β : ℝ≥0) {n : ℕ} [NeZero n]
    (i : Fin n) (A : Fin n → Shape) :=
  pathWeight L A * ENNReal.ofReal (flowG L β * chiReal L β * (A i).card *
    |contactResidual L β 1 (A i) (otherClustersUnion A i)|) *
    ENNReal.ofReal (pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 1)

private theorem close_mark {n : ℕ} [NeZero n] (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hL : 1 ≤ L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    (hdef : MomentBound L β) (hsum : LossSummable L β) (i : Fin n) :
    anchored L β 0 (marked L β i) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
        anchored L β 0 (cycleTest L β i.succ) := by
  let c := ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β)
  let f (A : Fin n → Shape) (B : Shape) :=
    c * massTest L β (A i) (otherClustersUnion (Fin.cons B A) i.succ)
  have he := Auxiliary574.close L β f (fun A => c * cycleTest L β i.succ A)
    (fun z A => congrArg (c * ·) (cycleTest_shift i.succ z A)) (by
      intro B A
      simp only [cycleTest, f, Fin.cons_succ]
      ac_rfl)
  rw [← anchored_mul _ c, he]
  -- Open the closing weight only after using the common-cluster upper bound.
  apply anchored_mono
  intro A
  unfold marked
  rw [mul_assoc]
  apply mul_le_mul_right
  refine (mul_le_mul_right (deficit_le hb hdef _ _ _) _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun B => ?_
  let F := otherClustersUnion (Fin.cons B A) i.succ
  have hCF : otherClustersUnion A i ⊆ F := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨j.succ, by simpa using hj, by simpa using hx⟩
  have hBF : B ⊆ F := fun x hx =>
    Finset.mem_biUnion.mpr ⟨0, by simpa using (Fin.succ_ne_zero i).symm, by simpa using hx⟩
  have hcard : (B.card : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := by
    exact_mod_cast Finset.card_le_card hBF
  have hv : test L β (A i) F = (F.card : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) *
      (ENNReal.ofReal |attachRate L β 1 (A i) - 1| +
        ENNReal.ofReal (contactLoss L β 1 (A i) F)) := by
    simp only [test, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_natCast, finLift_coe]
  have hζ0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  unfold f massTest
  rw [hv, show c = ENNReal.ofReal (flowG L β * chiReal L β) * ENNReal.ofReal (zetaReal L β)
      by rw [← ENNReal.ofReal_mul (by positivity)],
    ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β * chiReal L β * (A i).card),
    ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β * chiReal L β),
    ENNReal.ofReal_natCast, div_eq_mul_inv, pow_two]
  calc
    _ ≤ ENNReal.ofReal (flowG L β * chiReal L β) * (A i).card *
        (ENNReal.ofReal |attachRate L β 1 (A i) - 1| +
          ENNReal.ofReal (contactLoss L β 1 (A i) F)) *
        (Auxiliary574.q L β (pathUnion A) B * (mergeRate L (A 0) B *
          mergeRate L (A (Fin.rev 0)) B * ((F.card : ℝ≥0∞) * F.card))) := by
      gcongr
      exact residual_le hb hG hL hsum _ _ _ hCF
    _ = _ := by
      let z := ENNReal.ofReal (zetaReal L β)
      let g := ENNReal.ofReal (flowG L β * chiReal L β)
      let a : ℝ≥0∞ := (A i).card
      let b : ℝ≥0∞ := F.card
      let e := ENNReal.ofReal |attachRate L β 1 (A i) - 1| +
        ENNReal.ofReal (contactLoss L β 1 (A i) F)
      let p := Auxiliary574.q L β (pathUnion A) B
      let r := mergeRate L (A 0) B * mergeRate L (A (Fin.rev 0)) B
      change g * a * e * (p * (r * (b * b))) =
        p * (r * (g * z * (a * b * (b * z⁻¹ * e))))
      symm
      calc
        _ = (z * z⁻¹) * (g * a * e * (p * (r * (b * b)))) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hζ0 ENNReal.ofReal_ne_top, one_mul]

private theorem rotate {n : ℕ} (j : Fin (n + 1)) :
    anchored L β 0 (cycleTest L β j) = anchored L β 0 (cycleTest L β (0 : Fin (n + 1))) := by
  rw [Auxiliary574.anchored_congr_root L β 0 j _ (cycleTest_shift j)]
  let r : Equiv.Perm (Fin (n + 1)) := Equiv.addRight j
  have h0 : r 0 = j := zero_add _
  have hr (k : Fin (n + 1)) : r (finRotate (n + 1) k) = finRotate (n + 1) (r k) := by
    rw [finRotate_apply, finRotate_apply]
    change (k + 1) + j = (k + j) + 1
    ac_rfl
  let e : Equiv.Perm (Fin (n + 1) → Shape) := Equiv.arrowCongr r.symm (Equiv.refl Shape)
  unfold anchored
  symm
  rw [← e.tsum_eq]
  refine tsum_congr fun A => ?_
  have he : e A = A ∘ r := rfl
  have ht : tupleEvent (A ∘ r) = tupleEvent A := by
    ext ω
    simp only [tupleEvent, Set.mem_ofPred_eq, Function.comp_apply]
    refine and_congr ⟨fun h k => ?_, fun h k => h _⟩ (r.injective_comp A)
    obtain ⟨l, rfl⟩ := r.surjective k
    exact h l
  have hw : cycleWeight L (shapes (A ∘ r)) = cycleWeight L (shapes A) := by
    unfold cycleWeight
    simp only [shapes, Function.comp_apply, hr]
    exact Equiv.prod_comp r (fun k => mergeRate L (A k) (A (finRotate (n + 1) k)))
  have hF : otherClustersUnion (A ∘ r) 0 = otherClustersUnion A j := by
    ext x
    simp only [otherClustersUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.comp_apply]
    exact ⟨fun ⟨k, hk, hx⟩ => ⟨r k, fun h => hk (r.injective (h.trans h0.symm)), hx⟩,
      fun ⟨k, hk, hx⟩ => by
        obtain ⟨l, rfl⟩ := r.surjective k
        exact ⟨l, fun h => hk (h ▸ h0), hx⟩⟩
  rw [he, ht, cycleTest, cycleTest, hw, hF, Function.comp_apply, h0]

open Auxiliary538 (jmass)

private theorem other_cons {n : ℕ} (U : Shape) (A : Fin n → Shape) :
    otherClustersUnion (Fin.cons U A) 0 = pathUnion A := by
  ext x
  simp only [otherClustersUnion, pathUnion, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, hx⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    exact ⟨i, hx⟩
  · exact fun ⟨k, hx⟩ => ⟨k.succ, Fin.succ_ne_zero k, hx⟩

private theorem sum_jmass (U F : Shape) : ∑ b ∈ F, jmass L U b = mergeRate L U F := by
  unfold mergeRate jmass
  rw [tsum_comm (ι := (U : Set Site))]
  exact (Finset.tsum_subtype' F _).symm

private noncomputable def contacts (L : ℕ) (β : ℝ≥0) (U F : Shape) (b c : Site) :=
  jmass L U b * jmass L U c * massTest L β U F

private noncomputable def beforeMass {d : ℕ} (L : ℕ) (β : ℝ≥0) (U F : Shape)
    (b c : Site) (A : Fin (d + 1) → Shape) :=
  ∫⁻ ω, (Auxiliary556.before F b c A).indicator (Auxiliary711.test U F ∘ closeAt F) ω
    ∂percolationMeasure L β

private theorem resolve_before {d : ℕ} {U : Shape} (hU : (0 : Site) ∈ U)
    (A : Fin (d + 1) → Shape) :
    (∑' F : Shape, ∑ b ∈ F, ∑ c ∈ F, contacts L β U F b c * beforeMass L β U F b c A) =
      mergeRate L U (A 0) * mergeRate L U (A (Fin.last d)) *
        massTest L β U (pathUnion A) * percolationMeasure L β (tupleEvent (Fin.cons U A)) := by
  classical
  rw [tsum_eq_single (pathUnion A)]
  · have h (b c : Site) :
        beforeMass L β U (pathUnion A) b c A =
          if b ∈ A 0 ∧ c ∈ A (Fin.last d)
          then percolationMeasure L β (tupleEvent (Fin.cons U A)) else 0 := by
      unfold beforeMass
      rw [Auxiliary711.test_pre hU, lintegral_indicator_const (Auxiliary574.tupleEvent_meas _)]
      split <;> simp
    simp_rw [h, contacts, ← sum_jmass, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_subset (Auxiliary556.included A 0) (fun b _ hb => ?_)).symm.trans ?_
    · simp [hb]
    · refine Finset.sum_congr rfl fun b hb => ?_
      refine (Finset.sum_subset (Auxiliary556.included A (Fin.last d)) (fun c _ hc => ?_)).symm.trans ?_
      · simp [hc]
      · rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc => ?_
        simp [hb, hc]
  · intro F hF
    have h (b c : Site) : Auxiliary556.before F b c A = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hw => hF hw.2.1.symm
    simp [beforeMass, h]

private noncomputable def afterMass (d : ℕ) (U F : Shape) (b c : Site) (ω : Cfg) :=
  if cluster ω b = (F : Set Site) then
    ((pivotalDist ω b c).choose d : ℝ≥0∞) * Auxiliary711.test U F (closeAt F ω) else 0

private theorem after_meas (d : ℕ) (U F : Shape) (b c : Site) :
    Measurable (afterMass d U F b c) :=
  Measurable.ite (measurableSet_cluster_eq b F)
    (((measurable_of_countable (fun p : ℕ => (p.choose d : ℝ≥0∞))).comp
        (Auxiliary107.pivotalDist_measurable b c)).mul ((Auxiliary711.test_meas U F).comp (measurable_closeAt F)))
    measurable_const

private theorem after_eq (d : ℕ) (U F : Shape) {b : Site} (hb : b ∈ F) (c : Site) (ω : Cfg) :
    afterMass d U F b c ω =
      if cluster ω 0 = (U : Set Site) ∧ (F : Set Site) ∈ clusters ω ∧ F ≠ U
      then ((pivotalDist ω b c).choose d : ℝ≥0∞) else 0 := by
  unfold afterMass
  by_cases hF : cluster ω b = (F : Set Site)
  · rw [ite_eq_left hF]
    have hcl : (F : Set Site) ∈ clusters ω := ⟨b, hF⟩
    by_cases h0 : (0 : Site) ∈ F
    · have h0F : cluster ω 0 = (F : Set Site) :=
        (cluster_eq_of_mem (hF ▸ h0)).trans hF
      have hn : ¬ (cluster ω 0 = (U : Set Site) ∧ (F : Set Site) ∈ clusters ω ∧ F ≠ U) :=
        fun ⟨h, _, hne⟩ => hne (Finset.coe_injective (h0F.symm.trans h))
      simp [Auxiliary711.test, h0, hn]
    · have hout : ∀ u ∈ cluster ω 0, u ∉ F := by
        intro u hu huf
        apply h0
        have hub : u ∈ cluster ω b := hF ▸ (show u ∈ (F : Set Site) from huf)
        have hEq := (cluster_eq_of_mem hu).symm.trans (cluster_eq_of_mem hub)
        exact show (0 : Site) ∈ (F : Set Site) from (hEq.trans hF) ▸ mem_cluster_self ω 0
      have hsame := Auxiliary530.cluster_closeAt_eq_of_disjoint hout
      by_cases hU : cluster ω 0 = (U : Set Site)
      · have hzero : (0 : Site) ∈ (U : Set Site) := hU ▸ mem_cluster_self ω 0
        have hne : F ≠ U := fun h => h0 (h.symm ▸ hzero)
        simp [Auxiliary711.test, Auxiliary711.seed, h0, hsame, hU, hcl, hne]
      · simp [Auxiliary711.test, Auxiliary711.seed, h0, hsame, hU]
  · have hn : ¬ (F : Set Site) ∈ clusters ω :=
      fun h => hF (Auxiliary556.component h hb).symm
    simp [hF, hn]

private noncomputable def afterRow (L : ℕ) (β : ℝ≥0) (d : ℕ) (U : Shape) (ω : Cfg) :=
  ∑' F : Shape, ∑ b ∈ F, ∑ c ∈ F, contacts L β U F b c * afterMass d U F b c ω

private theorem afterRow_meas (d : ℕ) (U : Shape) : Measurable (afterRow L β d U) :=
  Measurable.tsum fun F =>
    Finset.measurable_fun_sum F fun b _ =>
      Finset.measurable_fun_sum F fun c _ => (after_meas d U F b c).const_mul _

private theorem switch_row (hs : Auxiliary556.Switch L β) (d : ℕ) {U : Shape} (hU : (0 : Site) ∈ U) :
    (∑' A : Fin (d + 1) → Shape, percolationMeasure L β (tupleEvent (Fin.cons U A)) *
      cycleTest L β 0 (Fin.cons U A)) =
      ENNReal.ofReal (switchingFactor L β ^ d) *
        ∫⁻ ω, afterRow L β d U ω ∂percolationMeasure L β := by
  let J := ENNReal.ofReal (switchingFactor L β ^ d)
  have hr (A : Fin (d + 1) → Shape) :
      percolationMeasure L β (tupleEvent (Fin.cons U A)) * cycleTest L β 0 (Fin.cons U A) =
        pathWeight L A * ∑' F : Shape, ∑ b ∈ F, ∑ c ∈ F,
          contacts L β U F b c * beforeMass L β U F b c A := by
    rw [resolve_before hU, cycleTest, other_cons, Auxiliary574.cycle_cons,
      Auxiliary45.mergeRate_symm L (A 0) U, Auxiliary45.mergeRate_symm L (A (Fin.rev 0)) U]
    simp only [Fin.cons_zero, Fin.rev_zero]
    ac_rfl
  simp only [hr, ← ENNReal.tsum_mul_left, Finset.mul_sum]
  rw [tsum_comm]
  unfold afterRow
  rw [lintegral_tsum (fun F => (Finset.measurable_fun_sum F fun b _ =>
    Finset.measurable_fun_sum F fun c _ => (after_meas d U F b c).const_mul
      (contacts L β U F b c)).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun F => ?_
  simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  rw [lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum _ fun c _ =>
    (after_meas d U F b c).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_finsetSum _ (fun c _ => (after_meas d U F b c).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hswap (A : Fin (d + 1) → Shape) :
      pathWeight L A * (contacts L β U F b c * beforeMass L β U F b c A) =
      contacts L β U F b c * (pathWeight L A * beforeMass L β U F b c A) := by ac_rfl
  rw [tsum_congr hswap, ENNReal.tsum_mul_left]
  have hs' : (∑' A, pathWeight L A * beforeMass L β U F b c A) =
      J * ∫⁻ ω, afterMass d U F b c ω ∂percolationMeasure L β :=
    Auxiliary556.fixed hs path_contact_pivotal_subset_bijection F b c hc d _ (Auxiliary711.test_meas U F)
  rw [hs', lintegral_const_mul _ (after_meas d U F b c)]
  change contacts L β U F b c * (J * _) = J * (contacts L β U F b c * _)
  exact mul_left_comm _ _ _

private noncomputable def chooseTest (L : ℕ) (β : ℝ≥0) (d : ℕ) : TwoTest :=
  fun ω A F _ _ _ y => ((pivotalDist ω (y 0) (y 1)).choose d : ℝ≥0∞) * test L β A F

private theorem twoRow_choose (d : ℕ) (ω : Cfg) (U F : Shape) :
    twoRow L U F (chooseTest L β d ω U F) =
      ∑ b ∈ F, ∑ c ∈ F, contacts L β U F b c * ((pivotalDist ω b c).choose d : ℝ≥0∞) := by
  let g (b c : Site) := ((pivotalDist ω b c).choose d : ℝ≥0∞)
  unfold twoRow chooseTest
  have hx (y : Fin 2 → (F : Set Site)) :
      (∑' x : Fin 2 → (U : Set Site), ∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) =
        jmass L U (y 0).val * jmass L U (y 1).val := by
    rw [Auxiliary538.tsum_fin_two_prod (fun j (x : (U : Set Site)) =>
      ENNReal.ofReal (interaction L ((y j).val - x.val))), Fin.prod_univ_two]
    rfl
  simp only [ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [tsum_comm (ι := Fin 2 → (U : Set Site))]
  simp_rw [ENNReal.tsum_mul_right, hx]
  rw [Auxiliary538.tsum_fin_two_eq (fun b c : (F : Set Site) =>
    (jmass L U b * jmass L U c) * (g b c * test L β U F))]
  let f (b c : Site) := (jmass L U b * jmass L U c) * (g b c * test L β U F)
  have hsum (b : Site) : (∑' c : (F : Set Site), f b c) = ∑ c ∈ F, f b c :=
    Finset.tsum_subtype' F (f b)
  rw [tsum_congr (fun b : (F : Set Site) => hsum b.val), Finset.tsum_subtype' F (fun b =>
    ∑ c ∈ F, f b c)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold f g contacts massTest
  ac_rfl

private theorem afterRow_eq {ω : Cfg} (hf : ∀ x, (cluster ω x).Finite) (d : ℕ)
    {U : Shape} (hU : cluster ω 0 = (U : Set Site)) :
    afterRow L β d U ω =
      ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ (U : Set Site)},
        twoRow L U F.val (chooseTest L β d ω U F.val) := by
  let S : Set Shape := {F | (F : Set Site) ∈ clusters ω ∧ F ≠ U}
  let e : S ≃ {F : Set Site // F ∈ clusters ω ∧ F ≠ (U : Set Site)} :=
    Equiv.ofBijective (fun F => ⟨F.val, F.2.1, fun he => F.2.2 (Finset.coe_injective he)⟩) (by
      refine ⟨fun F G he => Subtype.ext (Finset.coe_injective (congrArg Subtype.val he)), ?_⟩
      rintro ⟨C, hC, hne⟩
      have hfin : C.Finite := by obtain ⟨x, hx⟩ := hC; exact hx ▸ hf x
      refine ⟨⟨hfin.toFinset, ?_⟩, Subtype.ext hfin.coe_toFinset⟩
      change ((hfin.toFinset : Shape) : Set Site) ∈ clusters ω ∧ hfin.toFinset ≠ U
      exact ⟨hfin.coe_toFinset.symm ▸ hC,
        fun he => hne (hfin.coe_toFinset.symm.trans (congrArg (fun A : Shape => (A : Set Site)) he))⟩)
  calc
    _ = ∑' F : Shape, S.indicator
        (fun F => twoRow L U (F : Set Site) (chooseTest L β d ω U F)) F := by
      unfold afterRow
      refine tsum_congr fun F => ?_
      by_cases hF : F ∈ S
      · rw [indicator_of_mem hF, twoRow_choose]
        exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => by
          rw [after_eq d U F hb, ite_eq_left ⟨hU, hF.1, hF.2⟩]
      · rw [indicator_of_notMem hF]
        refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c _ => ?_
        rw [after_eq d U F hb, ite_eq_right (fun h => hF ⟨h.2.1, h.2.2⟩), mul_zero]
    _ = _ := (tsum_subtype S _).symm.trans (e.tsum_eq (fun F =>
      twoRow L U F.val (chooseTest L β d ω U F.val)))

private noncomputable def rawTwo (L : ℕ) (β : ℝ≥0) (d : ℕ) :=
  rootBracket L β (fun ω A => ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
    twoRow L A F.val (chooseTest L β d ω A F.val))

private theorem switch_cycle (hs : Auxiliary556.Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℕ) :
    anchored L β (0 : Fin (d + 2)) (cycleTest L β 0) =
      ENNReal.ofReal (switchingFactor L β ^ d) * rawTwo L β d := by
  let J := ENNReal.ofReal (switchingFactor L β ^ d)
  let e := Fin.consEquiv (fun _ : Fin (d + 2) => Shape)
  calc
    _ = J * ∑' U : Shape, (∫⁻ ω, afterRow L β d U ω ∂percolationMeasure L β) * rootFactor 0 U := by
      unfold anchored
      rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_congr fun U => ?_
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, ENNReal.tsum_mul_right]
      by_cases hU : (0 : Site) ∈ U
      · rw [switch_row hs d hU]
        exact mul_assoc _ _ _
      · simp [rootFactor, hU]
    _ = _ := by
      congr 1
      unfold rawTwo rootBracket
      simp_rw [← lintegral_mul_const _ (afterRow_meas d _)]
      rw [← lintegral_tsum (fun U => ((afterRow_meas d U).mul_const (rootFactor 0 U)).aemeasurable)]
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hf
      obtain ⟨U, hU⟩ := (hf 0).exists_finset_coe
      rw [tsum_eq_single U]
      · have h0 : (0 : Site) ∈ (U : Set Site) := hU.symm ▸ mem_cluster_self ω 0
        rw [afterRow_eq hf d hU.symm, rootFactor, indicator_of_mem h0, ← hU, div_eq_mul_inv]
        simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      · intro V hV
        have hne : cluster ω 0 ≠ (V : Set Site) := fun h => hV (Finset.coe_injective (h.symm.trans hU.symm))
        have hzero : afterRow L β d V ω = 0 := by
          unfold afterRow
          refine tsum_eq_zero_iff.mpr fun F => Finset.sum_eq_zero fun b hb' =>
            Finset.sum_eq_zero fun c _ => ?_
          rw [after_eq d V F hb', ite_eq_right (fun h => hne h.1), mul_zero]
        rw [hzero, zero_mul]

private theorem normalize (hL : 1 ≤ L) (hβ0 : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (d : ℕ) :
    (ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
        (ENNReal.ofReal (switchingFactor L β ^ d) * rawTwo L β d)) /
      ENNReal.ofReal (flowG L β ^ (d + 1 + 2) * chiReal L β ^ (d + 1 + 3) * zetaReal L β) =
    twoBracket L β (totalTest L β (d + 1)) := by
  let G := flowG L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let a := switchingFactor L β
  let s := clockScale L β
  let D := G ^ 2 * χ ^ 3
  let N := G ^ (d + 1 + 2) * χ ^ (d + 1 + 3)
  have ha : 0 < a := div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos (NNReal.coe_pos.mpr hβ0) (entryJ_pos hL))))
  have hs : 0 < s := Auxiliary710.clockScale_pos hL hβ0 hb
  have hN : 0 < N * ζ := by dsimp only [N, ζ, G, χ]; positivity
  have hD : 0 < D := by dsimp only [D, G, χ]; positivity
  have he : (ENNReal.ofReal (G * χ * ζ) * ENNReal.ofReal (a ^ d)) / ENNReal.ofReal (N * ζ) =
      (ENNReal.ofReal (s ^ d))⁻¹ / ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hG.le hχ.le) hζ.le),
      ← ENNReal.ofReal_div_of_pos hN, ← ENNReal.ofReal_inv_of_pos (pow_pos hs d),
      ← ENNReal.ofReal_div_of_pos hD]
    congr 1
    change G * χ * ζ * a ^ d / (N * ζ) = ((G * χ / a) ^ d)⁻¹ / D
    simp only [N, D, div_pow, inv_div, mul_pow, pow_add, pow_one]
    field_simp [hG.ne', hχ.ne', hζ.ne', ha.ne']
    ring
    rw [mul_inv_cancel₀ hζ.ne', one_mul]
  have hs' : (ENNReal.ofReal (s ^ d))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hs d)).ne'
  have ht : totalTest L β (d + 1) = fun ω A F b c x y =>
      (ENNReal.ofReal (s ^ d))⁻¹ * chooseTest L β d ω A F b c x y := by
    funext ω A F b c x y
    simp only [totalTest, weight, chooseTest, Nat.add_sub_cancel, mul_assoc]
    rfl
  rw [ht, two_constant hs']
  let R := rawTwo L β d
  change (ENNReal.ofReal (G * χ * ζ) * (ENNReal.ofReal (a ^ d) * R)) /
      ENNReal.ofReal (N * ζ) = (ENNReal.ofReal (s ^ d))⁻¹ * (R / ENNReal.ofReal D)
  calc
    _ = ((ENNReal.ofReal (G * χ * ζ) * ENNReal.ofReal (a ^ d)) / ENNReal.ofReal (N * ζ)) * R := by
      simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ac_rfl

private theorem marked_le (hL : 1 ≤ L) (hβ0 : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hs : Auxiliary556.Switch L β)
    (hdef : MomentBound L β) (hsum : LossSummable L β) (d : ℕ) (i : Fin (d + 1)) :
    (rootBracket L β fun ω K =>
      ∑' A : {A : Fin (d + 1) → Shape // shapes A ∈ cycleTuples (d + 1) ω K},
        marked L β i A.val) /
        ENNReal.ofReal (flowG L β ^ (d + 1 + 2) * chiReal L β ^ (d + 1 + 3) * zetaReal L β) ≤
      twoBracket L β (totalTest L β (d + 1)) := by
  rw [anchored_fin]
  refine (ENNReal.div_le_div_right (close_mark hb hL hG hχ hζ hdef hsum i) _).trans_eq ?_
  rw [rotate i.succ, switch_cycle hs hb]
  exact normalize hL hβ0 hb hG hχ hζ d

end Auxiliary1302

end Z6
