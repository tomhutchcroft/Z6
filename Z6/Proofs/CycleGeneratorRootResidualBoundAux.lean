module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec6
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.UnmarkedFirstPairContactLossBound
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5

/-! # Switching and joining estimates for the cycle generator residual -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary366

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Test := Config → Set Site → Set Site → Site → Site → Site → ℝ≥0∞

@[expose] noncomputable def contactBracket (L : ℕ) (β : ℝ≥0) (F : Test) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : clusters ω // (B : Set Site) ≠ A},
      (A.encard : ℝ≥0∞) * ∑' (v : (B : Set Site)) (x : A) (y : (B : Set Site))
        (x' : A) (y' : (B : Set Site)),
        ENNReal.ofReal (interaction L ((y : Site) - x)) *
        ENNReal.ofReal (interaction L ((y' : Site) - x')) * F ω A B y y' v) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

theorem contact_eq_arrows (L : ℕ) (β : ℝ≥0) (F : Test) :
    contactBracket L β F = rootBracket L β (fun ω A =>
      ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
        ∑' (_ : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
          (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
            F ω A H (y 0) (y 1) w) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
  classical
  unfold contactBracket
  congr 1
  congr 1
  funext ω A
  let e : {H : Set Site // H ∈ clusters ω ∧ H ≠ A} ≃
      {B : clusters ω // (B : Set Site) ≠ A} :=
    ⟨fun H => ⟨⟨H.val, H.prop.1⟩, H.prop.2⟩, fun B => ⟨B.val.val, B.val.prop, B.prop⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun H => ?_
  let J (x : A) (y : H.val) := ENNReal.ofReal (interaction L ((y : Site) - x))
  let W (w : H.val) (x : A) (y : H.val) (x' : A) (y' : H.val) :=
    J x y * J x' y' * F ω A H y y' w
  change (A.encard : ℝ≥0∞) * (∑' (w : H.val) (x : A) (y : H.val) (x' : A) (y' : H.val),
    W w x y x' y') = _
  rw [ENNReal.tsum_set_const]
  congr 1
  refine tsum_congr fun w => ?_
  rw [← (finTwoArrowEquiv A).symm.tsum_eq, tsum_prod']
  have h (x x' : A) : (∑' p : Fin 2 → H.val,
        (∏ j, J ((finTwoArrowEquiv A).symm (x, x') j) (p j)) * F ω A H (p 0) (p 1) w) =
      ∑' (y : H.val) (y' : H.val), W w x y x' y' := by
    rw [← (finTwoArrowEquiv H.val).symm.tsum_eq, tsum_prod']
    exact tsum_congr fun y => tsum_congr fun y' => by
      simp [W, finTwoArrowEquiv, Fin.prod_univ_two]
  refine tsum_congr fun x => ?_
  rw [tsum_comm (f := fun y : H.val => fun x' : A => ∑' y' : H.val, W w x y x' y')]
  exact tsum_congr fun x' => (h x x').symm

private theorem mark_prod {r : ℕ} (c : Fin r → ℝ≥0∞) (l : List (Fin r)) :
    (∏ j, c j ^ markVector l j) = (l.map c).prod := by
  classical
  induction l with
  | nil => simp [markVector]
  | cons i l ih =>
    have he (j : Fin r) : markVector (i :: l) j = markVector l j + if j = i then 1 else 0 := by
      by_cases h : j = i
      · subst j
        simp [markVector]
      · simp [markVector, h, Ne.symm h]
    simp only [he, pow_add, Finset.prod_mul_distrib, ih, List.map_cons, List.prod_cons]
    rw [mul_comm]
    congr 1
    simp

private theorem sum_cycle_contacts {r : ℕ} (L : ℕ) (q : Fin r → Finset Site) :
    (∑' (u : (j : Fin r) → (q j : Set Site)) (z : (j : Fin r) → (q (finRotate r j) : Set Site)),
      ∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) =
        cycleWeight L (fun j => (q j : Set Site)) := by
  classical
  let (j : Fin r) : Fintype (q j : Set Site) := (q j).finite_toSet.fintype
  let (j : Fin r) : Fintype (q (finRotate r j) : Set Site) := (q (finRotate r j)).finite_toSet.fintype
  simp only [tsum_fintype, cycleWeight, mergeRate]
  calc
    _ = ∑ u : (j : Fin r) → (q j : Set Site), ∏ j, ∑ v : (q (finRotate r j) : Set Site),
        ENNReal.ofReal (interaction L (v.val - (u j).val)) :=
      Finset.sum_congr rfl fun u _ => (Fintype.prod_sum _).symm
    _ = _ := (Fintype.prod_sum (fun j (u : (q j : Set Site)) =>
      ∑ v : (q (finRotate r j) : Set Site), ENNReal.ofReal (interaction L (v.val - u.val)))).symm

private theorem volume_mark_le {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β)
    {r : ℕ} [NeZero r] (q : Fin r → Finset Site) (l : Fin r) :
    ((q l).card : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) ≤
      ENNReal.ofReal (normalizedVolume L β (q 0) + normalizedVolume L β (otherClustersUnion q 0)) := by
  have hZ (A : Finset Site) : normalizedVolume L β A = A.card / zetaReal L β := by
    simp [normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
  rw [hZ, hZ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hζ]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hζ.le
  by_cases hl : l = 0
  · subst l
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · have h : q l ⊆ otherClustersUnion q 0 := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨l, by simp [hl], hv⟩
    exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card h)

theorem cycle_input_le {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β)
    {r : ℕ} [NeZero r] (i : Fin r) (extra : Option (Fin r))
    (br : Set Site → Set Site → ℝ≥0∞) :
    rootBracket L β (fun ω K =>
      ∑' A : {A : Fin r → Finset Site // (fun j => (A j : Set Site)) ∈ cycleTuples r ω K},
        cycleWeight L (fun j => (A.val j : Set Site)) *
          (∏ l, ((A.val l).card : ℝ≥0∞) ^ (extra.elim (markVector [0, i])
            (fun l => markVector [0, i, l])) l) * br (A.val 0) (otherClustersUnion A.val 0)) /
        ENNReal.ofReal (if extra.isSome then zetaReal L β else 1) ≤
    ∫⁻ ω, ∑' q : {q : Fin r → Set Site // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
      let A := ⋃ j : {j : Fin r // j ≤ 0}, q.val j.val
      let H := ⋃ j : {j : Fin r // 0 < j}, q.val j.val
      if 0 ∈ A then
        (∑' (_ : q.val 0) (_ : q.val i) (u : (j : Fin r) → q.val j)
            (z : (j : Fin r) → q.val (finRotate r j)),
          (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
            (br A H * ENNReal.ofReal (if extra.isSome then
              normalizedVolume L β A + normalizedVolume L β H else 1))) / (A.encard : ℝ≥0∞)
      else 0 ∂percolationMeasure L β := by
  classical
  have hden : ENNReal.ofReal (if extra.isSome then zetaReal L β else 1) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by split <;> positivity)).ne'
  unfold rootBracket
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hden)]
  apply lintegral_mono
  intro ω
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  let S := {A : Fin r → Finset Site | (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}
  let Q := {q : Fin r → Set Site | (∀ j, q j ∈ clusters ω) ∧ Function.Injective q}
  let ι : S → Q := fun A => ⟨(fun j => (A.val j : Set Site)), A.prop.1, A.prop.2.1⟩
  have hι : Function.Injective ι := by
    intro A B h
    apply Subtype.ext
    funext j
    exact Finset.coe_injective (congrFun (congrArg Subtype.val h) j)
  refine CompleteLattice.summable.tsum_le_tsum_of_inj ι hι (fun _ _ => zero_le) ?_
    CompleteLattice.summable
  intro A
  have hA₀ : (A.val 0 : Set Site) = cluster ω 0 := A.prop.2.2
  have hU : (⋃ j : {j : Fin r // j ≤ 0}, (A.val j.val : Set Site)) = A.val 0 := by
    ext v
    simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨j, hj, hv⟩ => (le_antisymm hj (Fin.zero_le j)) ▸ hv,
      fun hv => ⟨0, le_rfl, hv⟩⟩
  have hH : (⋃ j : {j : Fin r // 0 < j}, (A.val j.val : Set Site)) = otherClustersUnion A.val 0 := by
    ext v
    simp only [Set.mem_iUnion, Subtype.exists, Finset.mem_coe, otherClustersUnion, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [exists_prop, Fin.pos_iff_ne_zero]
  change _ ≤ (if 0 ∈ ⋃ j : {j : Fin r // j ≤ 0}, (A.val j.val : Set Site) then _ else 0)
  simp only [ι, hU, hH, hA₀ ▸ mem_cluster_self ω 0, ↓reduceIte, ← hA₀,
    ENNReal.tsum_set_const, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    sum_cycle_contacts, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  let D := cycleWeight L (fun j => (A.val j : Set Site)) *
    ((A.val 0).card : ℝ≥0∞) * ((A.val i).card : ℝ≥0∞) * br (A.val 0) (otherClustersUnion A.val 0) *
      ((A.val 0).card : ℝ≥0∞)⁻¹
  cases extra with
  | none =>
    simp only [Option.elim, Option.isSome, Bool.false_eq_true, ↓reduceIte, mark_prod,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ENNReal.ofReal_one, inv_one]
    exact le_of_eq (by ring)
  | some l =>
    simp only [Option.elim, Option.isSome, ↓reduceIte, mark_prod, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    calc
      _ = D * (((A.val l).card : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) := by
        unfold D
        rw [div_eq_mul_inv]
        ring
      _ ≤ D * ENNReal.ofReal (normalizedVolume L β (A.val 0) +
          normalizedVolume L β (otherClustersUnion A.val 0)) :=
        mul_le_mul' le_rfl (volume_mark_le hζ A.val l)
      _ = _ := by unfold D; ring

theorem count_choose_bound {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (i : Fin r) (hi : i ≠ 0) (ω : Config) (y y' v : Site) (n : ℝ) (hn : 0 < n) :
    ENNReal.ofReal (n ^ (r - 2))⁻¹ *
      (((pivotalBonds ω y y' ∩ pivotalBonds ω y v).ncard).choose (i.val - 1) : ℝ≥0∞) *
      (((pivotalBonds ω y' y ∩ pivotalBonds ω y' v).ncard).choose (r - i.val - 1) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / n) ^ (r - 2)) := by
  let a := ((pivotalBonds ω y y' ∩ pivotalBonds ω y v).ncard).choose (i.val - 1)
  let b := ((pivotalBonds ω y' y ∩ pivotalBonds ω y' v).ncard).choose (r - i.val - 1)
  let N := pivotalDist ω y v + pivotalDist ω y' v
  have hs (x x' : Site) : (pivotalBonds ω x x' ∩ pivotalBonds ω x v).ncard ≤ pivotalDist ω x v := by
    by_cases hv : v ∈ cluster ω x
    · exact Set.ncard_le_ncard inter_subset_right (pivotalBonds_finite hv)
    · have he : pivotalBonds ω x v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hv h.2.1
      simp [he, pivotalDist]
  have ha : a ≤ N ^ (i.val - 1) := (Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left ((hs _ _).trans (Nat.le_add_right _ _)) _)
  have hb : b ≤ N ^ (r - i.val - 1) := (Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left ((hs _ _).trans (Nat.le_add_left _ _)) _)
  have he : i.val - 1 + (r - i.val - 1) = r - 2 := by
    have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have := i.isLt
    omega
  have hprod : a * b ≤ N ^ (r - 2) := by
    simpa only [← pow_add, he] using Nat.mul_le_mul ha hb
  change ENNReal.ofReal (n ^ (r - 2))⁻¹ * (a : ℝ≥0∞) * (b : ℝ≥0∞) ≤ _
  have hcast : ENNReal.ofReal ((n ^ (r - 2))⁻¹ * (a : ℝ) * b) =
      ENNReal.ofReal (n ^ (r - 2))⁻¹ * (a : ℝ≥0∞) * (b : ℝ≥0∞) := by
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (n ^ (r - 2))⁻¹ * (a : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (n ^ (r - 2))⁻¹), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hn _)]
  rw [← hcast]
  apply ENNReal.ofReal_le_ofReal
  calc (n ^ (r - 2))⁻¹ * (a : ℝ) * b ≤ (N : ℝ) ^ (r - 2) / n ^ (r - 2) := by
        rw [div_eq_inv_mul, mul_assoc]
        gcongr
        exact_mod_cast hprod
    _ ≤ _ := by rw [← div_pow]; gcongr; linarith

abbrev OneTest := Config → Set Site → Set Site → Site → Site → ℝ≥0∞

@[expose] noncomputable def oneContact (L : ℕ) (β : ℝ≥0) (F : OneTest) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
      (A.encard : ℝ≥0∞) * ∑' (u : A) (x : H.val),
        ENNReal.ofReal (interaction L ((x : Site) - u)) * ∑' (v : H.val), F ω A H x v) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private noncomputable def contactWeight (L : ℕ) (u x v : Site) (ω : Config) : ℝ≥0∞ :=
  if u ∈ cluster ω 0 ∧ x ∉ cluster ω 0 ∧ v ∈ cluster ω x
  then ENNReal.ofReal (interaction L (x - u)) else 0

private theorem measurable_contactWeight (L : ℕ) (u x v : Site) :
    Measurable (contactWeight L u x v) := by
  unfold contactWeight
  exact Measurable.ite ((measurableSet_mem_cluster u).inter
    ((measurableSet_mem_cluster x).compl.inter ((Bridge.measurable_cluster x)
      (measurableSet_mem v)))) measurable_const measurable_const

private theorem oneContact_sites {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : OneTest) :
    oneContact L β F = (∫⁻ ω, ∑' (x : Site) (u : Site) (v : Site),
      contactWeight L u x v ω * F ω (cluster ω 0) (cluster ω x) x v ∂percolationMeasure L β) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  classical
  unfold oneContact rootBracket
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary538.ae_all_cluster_finite hβ] with ω hf
  let A := cluster ω 0
  have ha₀ : (A.encard : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Set.encard_ne_zero.mpr ⟨0, mem_cluster_self ω 0⟩
  have haT : (A.encard : ℝ≥0∞) ≠ ⊤ := by exact_mod_cast (hf 0).encard_lt_top.ne
  rw [ENNReal.tsum_mul_left, div_eq_mul_inv, mul_right_comm _ _ _,
    ENNReal.mul_inv_cancel ha₀ haT, one_mul]
  let f (x : Site) (H : Set Site) := ∑' u : A,
    ENNReal.ofReal (interaction L (x - u)) * ∑' v : H, F ω A H x v
  have hsum (H : Set Site) : (∑' (u : A) (x : H),
        ENNReal.ofReal (interaction L ((x : Site) - u)) * ∑' v : H, F ω A H x v) =
      ∑' x : H, f x H := tsum_comm
  have he : (∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A}, ∑' (u : A) (x : H.val),
      ENNReal.ofReal (interaction L ((x : Site) - u)) * ∑' v : H.val, F ω A H x v) =
      ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A}, ∑' x : H.val, f x H :=
    tsum_congr fun H => hsum H
  rw [he, Auxiliary59.weighted_cluster_partition ω A f]
  refine tsum_congr fun x => ?_
  have hx : cluster ω x = A ↔ x ∈ A :=
    ⟨fun h => h ▸ mem_cluster_self ω x, cluster_eq_of_mem⟩
  by_cases h : x ∈ A
  · simp [hx.mpr h, contactWeight, show x ∈ cluster ω 0 from h]
  · simp only [show ¬cluster ω x = A from fun he => h (hx.mp he), ↓reduceIte]
    let H := cluster ω x
    unfold f
    rw [tsum_subtype A (fun u => ENNReal.ofReal (interaction L (x - u)) * ∑' v : H, F ω A H x v)]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu, ← ENNReal.tsum_mul_left,
        tsum_subtype H (fun v => ENNReal.ofReal (interaction L (x - u)) * F ω A H x v)]
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ H
      · rw [Set.indicator_of_mem hv]
        simp [contactWeight, show u ∈ cluster ω 0 from hu,
          show x ∉ cluster ω 0 from h, show v ∈ cluster ω x from hv]
        rfl
      · rw [Set.indicator_of_notMem hv]
        simp [contactWeight, show v ∉ cluster ω x from hv]
    · rw [Set.indicator_of_notMem hu]
      simp [contactWeight, show u ∉ cluster ω 0 from hu]

theorem oneContact_base {L : ℕ} {β : ℝ≥0}
    (f : Set Site → Set Site → ℝ≥0∞) :
    oneContact L β (fun _ A H _ _ => f A H) =
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
          (A.encard : ℝ≥0∞) * (H.val.encard : ℝ≥0∞) * mergeRate L A H * f A H) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  unfold oneContact
  rw [Auxiliary530.one_const_eq_pair]

theorem contact_reduce {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (K : ℝ≥0∞) (hK : K ≠ ⊤) (F : Test) (f : OneTest)
    (hf : ∀ ω A H y y' v, F ω A H y y' v ≤ K * (f ω A H y v + f ω A H y' v)) :
    contactBracket L β F ≤ K * 2 * oneContact L β (fun ω A H y v =>
      (mergeRate L A H / ENNReal.ofReal (flowG L β * chiReal L β)) * f ω A H y v) := by
  classical
  let Y (A H : Set Site) := mergeRate L A H / ENNReal.ofReal (flowG L β * chiReal L β)
  have hL (A H : Set Site) (ω : Config) (v : H) :
      (∑' (x : A) (y : H) (x' : A) (y' : H),
        ENNReal.ofReal (interaction L ((y : Site) - x)) *
        ENNReal.ofReal (interaction L ((y' : Site) - x')) * F ω A H y y' v) ≤
      K * 2 * (mergeRate L A H * ∑' (x : A) (y : H),
        ENNReal.ofReal (interaction L ((y : Site) - x)) * f ω A H y v) := by
    let J (x : A) (y : H) := ENNReal.ofReal (interaction L ((y : Site) - x))
    let t (y : H) := f ω A H y v
    let S (y : H) (y' : H) := t y + t y'
    change (∑' (x : A) (y : H) (x' : A) (y' : H), J x y * J x' y' * F ω A H y y' v) ≤ _
    let w : ℝ≥0∞ := ∑' (x : A) (y : H), J x y
    change _ ≤ K * 2 * (w * ∑' (x : A) (y : H), J x y * t y)
    have hprod₁ : (∑' (x : A) (y : H) (x' : A) (y' : H), J x y * J x' y' * t y) =
        w * ∑' (x : A) (y : H), J x y * t y := by
      simp_rw [mul_right_comm (J _ _) (J _ _) (t _), ENNReal.tsum_mul_left]
      change (∑' (x : A) (y : H), J x y * t y * w) = _
      simp only [ENNReal.tsum_mul_right, mul_comm w]
    have hprod₂ : (∑' (x : A) (y : H) (x' : A) (y' : H), J x y * J x' y' * t y') =
        w * ∑' (x : A) (y : H), J x y * t y := by
      simp_rw [mul_assoc, ENNReal.tsum_mul_left]
      simp only [ENNReal.tsum_mul_right, w]
    calc
      _ ≤ ∑' (x : A) (y : H) (x' : A) (y' : H), K * (J x y * J x' y' * S y y') :=
        tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun x' => tsum_le_tsum fun y' => by
          rw [mul_left_comm K]
          exact mul_le_mul' le_rfl (hf ω A H y y' v)
      _ = _ := by
        simp only [S, mul_add, ENNReal.tsum_mul_left, tsum_add, hprod₁, hprod₂]
        ring
  have d0 : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hD : ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * ENNReal.ofReal (flowG L β * chiReal L β) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  let d := ENNReal.ofReal (flowG L β * chiReal L β)
  let e := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hdT : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd (A H : Set Site) : d * Y A H = mergeRate L A H := ENNReal.mul_div_cancel d0 hdT
  let R (ω : Config) (A : Set Site) :=
    ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
      (A.encard : ℝ≥0∞) * ∑' (x : A) (y : H.val),
          ENNReal.ofReal (interaction L ((y : Site) - x)) * ∑' (v : H.val), Y A H * f ω A H y v
  have hpt (ω : Config) (A : Set Site) :
      (∑' B : {B : clusters ω // (B : Set Site) ≠ A},
        (A.encard : ℝ≥0∞) * ∑' (v : (B : Set Site)) (x : A) (y : (B : Set Site))
          (x' : A) (y' : (B : Set Site)),
          ENNReal.ofReal (interaction L ((y : Site) - x)) *
          ENNReal.ofReal (interaction L ((y' : Site) - x')) * F ω A B y y' v) ≤
        (K * 2 * d) * R ω A := by
    let equiv : {H : Set Site // H ∈ clusters ω ∧ H ≠ A} ≃
        {B : clusters ω // (B : Set Site) ≠ A} :=
      ⟨fun H => ⟨⟨H.val, H.prop.1⟩, H.prop.2⟩, fun B => ⟨B.val.val, B.val.prop, B.prop⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← equiv.tsum_eq]
    unfold R
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun H => ?_
    let J (x : A) (y : H.val) := ENNReal.ofReal (interaction L ((y : Site) - x))
    have hs : (∑' (v : H.val) (x : A) (y : H.val), J x y * f ω A H y v) =
        ∑' (x : A) (y : H.val) (v : H.val), J x y * f ω A H y v := by
      rw [tsum_comm (f := fun v : H.val => fun x : A => ∑' y : H.val, J x y * f ω A H y v)]
      exact tsum_congr fun x => tsum_comm
    change _ ≤ (K * 2 * d) * ((A.encard : ℝ≥0∞) * ∑' (x : A) (y : H.val),
      J x y * ∑' (v : H.val), Y A H * f ω A H y v)
    calc
      _ ≤ (A.encard : ℝ≥0∞) * ∑' (v : H.val), K * 2 * (mergeRate L A H *
          ∑' (x : A) (y : H.val), J x y * f ω A H y v) :=
        mul_le_mul' le_rfl (tsum_le_tsum fun v => hL A H ω v)
      _ = _ := by
        simp only [ENNReal.tsum_mul_left, ← mul_assoc]
        rw [show (∑' (v : H.val) (x : A) (y : H.val), J x y * f ω A H y v) = _ from hs]
        have hh : (∑' (x : A) (y : H.val), J x y * Y A H * ∑' (v : H.val), f ω A H y v) =
            Y A H * ∑' (x : A) (y : H.val) (v : H.val), J x y * f ω A H y v := by
          simp_rw [mul_comm (J _ _) (Y A H), mul_assoc, ENNReal.tsum_mul_left]
        rw [hh, ← hd]
        ring
  have hc := Auxiliary532.rb_mono L β hpt
  rw [Auxiliary532.rb_const_mul L β _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (by norm_num)) hdT)] at hc
  unfold contactBracket
  rw [hD]
  refine (ENNReal.div_le_div_right hc _).trans_eq ?_
  change (K * 2 * d * rootBracket L β R) / (e * d) = K * 2 * (rootBracket L β R / e)
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inr hdT) (.inr d0), div_eq_mul_inv]
  calc
    _ = (d * d⁻¹) * (K * 2 * (e⁻¹ * rootBracket L β R)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel d0 hdT, one_mul, mul_comm e⁻¹]

abbrev Marks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)

@[expose] noncomputable def marks (L : ℕ) (β : ℝ≥0) (n : ℝ) (ω : Config)
    (A H : Set Site) (x v : Site) : Marks :=
  ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β),
    (H.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β),
    mergeRate L A H / ENNReal.ofReal (flowG L β * chiReal L β),
    fun _ => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / n))

private theorem measurable_dist (n : ℝ) (x v : Site) :
    Measurable fun ω => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / n) :=
  (measurable_of_countable (fun d : ℕ => ENNReal.ofReal ((d : ℝ) / n))).comp
    (Auxiliary631.measurable_pivotalDist x v)

private theorem measurable_marks (L : ℕ) (β : ℝ≥0) (n : ℝ) (x v : Site) :
    Measurable fun ω => marks L β n ω (cluster ω 0) (cluster ω x) x v := by
  unfold marks
  refine ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).div_const _).prodMk ?_
  refine ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).div_const _).prodMk ?_
  exact (((Auxiliary282.measurable_mergeRate L).comp ((Bridge.measurable_cluster 0).prodMk
    (Bridge.measurable_cluster x))).div_const _).prodMk (Measurable.of_eval fun _ => measurable_dist n x v)

/-- The site-resolved joining law records two volumes, the merger rate, and one pivotal distance. -/
noncomputable def marksLaw (L : ℕ) (β : ℝ≥0) (n : ℝ) : Measure Marks :=
  (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))⁻¹ •
    Measure.sum fun j : Site × Site × Site =>
      ((percolationMeasure L β).withDensity (contactWeight L j.2.1 j.1 j.2.2)).map
        (fun ω => marks L β n ω (cluster ω 0) (cluster ω j.1) j.1 j.2.2)

theorem marks_integral {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℝ) (f : Marks → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂marksLaw L β n = oneContact L β (fun ω A H x v => f (marks L β n ω A H x v)) := by
  rw [marksLaw, lintegral_smul_measure, lintegral_sum_measure, oneContact_sites hβ, ENNReal.div_eq_inv_mul]
  congr 1
  have ht (j : Site × Site × Site) :
      (∫⁻ p, f p ∂((percolationMeasure L β).withDensity (contactWeight L j.2.1 j.1 j.2.2)).map
        (fun ω => marks L β n ω (cluster ω 0) (cluster ω j.1) j.1 j.2.2)) =
      ∫⁻ ω, contactWeight L j.2.1 j.1 j.2.2 ω *
        f (marks L β n ω (cluster ω 0) (cluster ω j.1) j.1 j.2.2) ∂percolationMeasure L β := by
    rw [lintegral_map hf (measurable_marks L β n j.1 j.2.2)]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_contactWeight L _ _ _)
      (hf.comp (measurable_marks L β n _ _))
  simp_rw [ht]
  have hmm (j : Site × Site × Site) : AEMeasurable (fun ω => contactWeight L j.2.1 j.1 j.2.2 ω *
      f (marks L β n ω (cluster ω 0) (cluster ω j.1) j.1 j.2.2)) (percolationMeasure L β) :=
    ((measurable_contactWeight L j.2.1 j.1 j.2.2).mul
      (hf.comp (measurable_marks L β n j.1 j.2.2))).aemeasurable
  rw [← lintegral_tsum hmm]
  apply lintegral_congr
  intro ω
  rw [tsum_prod']
  exact tsum_congr fun x => tsum_prod'

@[expose] noncomputable def markSize (p : Marks) : ℝ≥0∞ :=
  1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i

private theorem measurable_markSize : Measurable markSize := by
  unfold markSize
  fun_prop

noncomputable def tailTest (c g : ℝ≥0∞) (r : ℕ) (p : Marks) : ℝ≥0∞ :=
  if c < markSize p then markSize p ^ r * p.2.2.1 * g else 0

private theorem measurable_tailTest (c g : ℝ≥0∞) (r : ℕ) : Measurable (tailTest c g r) := by
  unfold tailTest
  exact Measurable.ite (measurableSet_lt measurable_const measurable_markSize)
    (((measurable_markSize.pow_const _).mul measurable_snd.snd.fst).mul_const _) measurable_const

theorem marks_tail {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℝ) (r : ℕ) (c g B : ℝ≥0∞)
    (h : (∫⁻ p in {p | c < markSize p}, markSize p ^ r * p.2.2.1 * g ∂marksLaw L β n) ≤ B) :
    oneContact L β (fun ω A H x v => tailTest c g r (marks L β n ω A H x v)) ≤ B := by
  rw [← marks_integral hβ _ _ (measurable_tailTest c g r)]
  convert h using 1
  rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_markSize)]
  apply lintegral_congr
  intro p
  by_cases hp : c < markSize p <;> simp [tailTest, hp]

private theorem cutoff_point {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β)
    (r : ℕ) (hr : 2 ≤ r) (n : ℝ) (hn : 0 ≤ n) (ω : Config) (A H : Set Site) (x v : Site)
    (br : ℝ) (extra : Bool) (c D g : ℝ≥0∞) (hbr : ENNReal.ofReal br ≤ D * g) :
    let p := marks L β n ω A H x v
    p.2.2.1 * ENNReal.ofReal ((1 + ((pivotalDist ω x v : ℝ) / n)) ^ (r - 2) * br *
        (if extra then normalizedVolume L β A + normalizedVolume L β H else 1)) ≤
      c ^ r * (p.2.2.1 * ENNReal.ofReal br) + D * tailTest c g r p := by
  intro p
  let T := markSize p
  let d := (pivotalDist ω x v : ℝ) / n
  let Z (A : Set Site) := normalizedVolume L β A
  let V := if extra then Z A + Z H else 1
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hn
  have hZ (A : Set Site) : 0 ≤ Z A := div_nonneg ENNReal.toReal_nonneg hζ.le
  have hv : 0 ≤ V := by unfold V; split; exact add_nonneg (hZ _) (hZ _); exact zero_le_one
  have h1 : 1 ≤ T := by
    unfold T markSize
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hdT : 1 + ENNReal.ofReal d ≤ T := by
    simp only [T, markSize, Fin.sum_univ_one]
    change 1 + ENNReal.ofReal d ≤ 1 + p.1 + p.2.1 + p.2.2.1 + ENNReal.ofReal d
    apply add_le_add_left
    calc
      (1 : ℝ≥0∞) ≤ 1 + p.1 := le_self_add
      _ ≤ 1 + p.1 + p.2.1 := le_self_add
      _ ≤ _ := le_self_add
  have hz (A : Set Site) : ENNReal.ofReal (Z A) ≤ (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
    rw [show Z A = ((A.encard : ℝ≥0∞)).toReal / zetaReal L β from rfl, ENNReal.ofReal_div_of_pos hζ]
    exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _
  have hVT : ENNReal.ofReal V ≤ T := by
    unfold V
    split
    · rw [ENNReal.ofReal_add (hZ A) (hZ H)]
      have hh := add_le_add (hz A) (hz H)
      refine hh.trans ?_
      change p.1 + p.2.1 ≤ T
      unfold T markSize
      exact (le_add_self : p.1 + p.2.1 ≤ 1 + (p.1 + p.2.1)).trans (by
        rw [← add_assoc]
        exact le_self_add.trans le_self_add)
    · simpa using h1
  have hP : ENNReal.ofReal ((1 + d) ^ (r - 2)) * ENNReal.ofReal V ≤ T ^ r := by
    rw [ENNReal.ofReal_pow (by positivity) _, ENNReal.ofReal_add zero_le_one hd, ENNReal.ofReal_one]
    calc
      _ ≤ T ^ (r - 2) * T := mul_le_mul' (pow_le_pow_left' hdT _) hVT
      _ ≤ T ^ r := by rw [← pow_succ]; exact pow_le_pow_right' h1 (by omega)
  change p.2.2.1 * ENNReal.ofReal ((1 + d) ^ (r - 2) * br * V) ≤ _
  rw [ENNReal.ofReal_mul' hv, ENNReal.ofReal_mul (by positivity : 0 ≤ (1+d)^(r-2))]
  calc
    _ = (ENNReal.ofReal ((1 + d) ^ (r - 2)) * ENNReal.ofReal V) *
        (p.2.2.1 * ENNReal.ofReal br) := by ring
    _ ≤ T ^ r * (p.2.2.1 * ENNReal.ofReal br) := mul_le_mul' hP le_rfl
    _ ≤ _ := by
      by_cases hc : c < T
      · have h := mul_le_mul' (le_rfl : T ^ r ≤ T ^ r) (mul_le_mul' (le_rfl : p.2.2.1 ≤ p.2.2.1) hbr)
        have ht : D * tailTest c g r p = T ^ r * (p.2.2.1 * (D * g)) := by
          simp only [tailTest, show c < markSize p from hc, ↓reduceIte]
          ring
        rw [ht]
        exact h.trans le_add_self
      · exact (mul_le_mul' (pow_le_pow_left' (le_of_not_gt hc) _) le_rfl).trans le_self_add

/-- Under the joining law, cap the volume and pivotal factors with the same mark sum. -/
theorem oneContact_cutoff {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (r : ℕ) (hr : 2 ≤ r) (n : ℝ) (hn : 0 ≤ n)
    (br : Set Site → Set Site → ℝ) (extra : Bool) (c D g : ℝ≥0∞)
    (hbr : ∀ A H : Set Site, A.Finite → H.Finite → A.Nonempty → Disjoint A H →
      ENNReal.ofReal (br A H) ≤ D * g) :
    let Y := fun A H => mergeRate L A H / ENNReal.ofReal (flowG L β * chiReal L β)
    oneContact L β (fun ω A H x v => Y A H * ENNReal.ofReal
      ((1 + ((pivotalDist ω x v : ℝ) / n)) ^ (r - 2) * br A H *
        (if extra then normalizedVolume L β A + normalizedVolume L β H else 1))) ≤
    c ^ r * oneContact L β (fun _ A H _ _ => Y A H * ENNReal.ofReal (br A H)) +
      D * oneContact L β (fun ω A H x v => tailTest c g r (marks L β n ω A H x v)) := by
  intro Y
  let f (ω : Config) (x u v : Site) := contactWeight L u x v ω *
    (Y (cluster ω 0) (cluster ω x) * ENNReal.ofReal (br (cluster ω 0) (cluster ω x)))
  let t (ω : Config) (x u v : Site) := contactWeight L u x v ω *
    tailTest c g r (marks L β n ω (cluster ω 0) (cluster ω x) x v)
  simp only [oneContact_sites hβ]
  have h (ω : Config) (hω : ∀ x, (cluster ω x).Finite) (x u v : Site) :
      contactWeight L u x v ω * (Y (cluster ω 0) (cluster ω x) * ENNReal.ofReal
        ((1 + ((pivotalDist ω x v : ℝ) / n)) ^ (r - 2) * br (cluster ω 0) (cluster ω x) *
          (if extra then normalizedVolume L β (cluster ω 0) + normalizedVolume L β (cluster ω x) else 1))) ≤
        c ^ r * f ω x u v + D * t ω x u v := by
    by_cases hx : x ∈ cluster ω 0
    · simp [contactWeight, hx, f, t]
    · have hdis : Disjoint (cluster ω 0) (cluster ω x) :=
        Auxiliary631.cluster_disjoint_of_ne (fun he => hx (he.symm ▸ mem_cluster_self ω x))
      have hb := hbr _ _ (hω 0) (hω x) ⟨0, mem_cluster_self ω 0⟩ hdis
      refine (mul_le_mul' (le_refl (contactWeight L u x v ω))
        (cutoff_point hζ r hr n hn ω _ _ x v _ extra c D g hb)).trans_eq ?_
      unfold f t
      simp only [marks, Y]
      ring
  have hle : (∫⁻ ω, ∑' (x : Site) (u : Site) (v : Site),
    contactWeight L u x v ω * (Y (cluster ω 0) (cluster ω x) * ENNReal.ofReal
      ((1 + ((pivotalDist ω x v : ℝ) / n)) ^ (r - 2) * br (cluster ω 0) (cluster ω x) *
        (if extra then normalizedVolume L β (cluster ω 0) + normalizedVolume L β (cluster ω x) else 1)))
        ∂percolationMeasure L β) ≤
      ∫⁻ ω, (∑' (x : Site) (u : Site) (v : Site), (c ^ r * f ω x u v + D * t ω x u v))
        ∂percolationMeasure L β := by
    apply lintegral_mono_ae
    filter_upwards [Auxiliary538.ae_all_cluster_finite hβ] with ω hω
    exact tsum_le_tsum fun x => tsum_le_tsum fun u => tsum_le_tsum fun v => h ω hω x u v
  refine (ENNReal.div_le_div_right hle _).trans_eq ?_
  let t₀ (ω : Config) := ∑' (x : Site) (u : Site) (v : Site), t ω x u v
  let f₀ (ω : Config) := ∑' (x : Site) (u : Site) (v : Site), f ω x u v
  have ht : Measurable t₀ :=
    Measurable.tsum fun x => Measurable.tsum fun u => Measurable.tsum fun v =>
      (measurable_contactWeight L u x v).mul ((measurable_tailTest c g r).comp
        (measurable_marks L β n x v))
  have hf : AEMeasurable f₀ (percolationMeasure L β) := by
    refine AEMeasurable.tsum fun x => AEMeasurable.tsum fun u => AEMeasurable.tsum fun v => ?_
    exact (measurable_contactWeight L u x v).aemeasurable.mul
      (Auxiliary538.aemeasurable_comp_cluster_two hβ 0 x (fun _ A H => Y A H * ENNReal.ofReal (br A H))
        (fun _ _ => measurable_const))
  have hi : (∫⁻ ω, c ^ r * f₀ ω + D * t₀ ω ∂percolationMeasure L β) =
      c ^ r * (∫⁻ ω, f₀ ω ∂percolationMeasure L β) + D * (∫⁻ ω, t₀ ω ∂percolationMeasure L β) :=
    (lintegral_add_right (fun ω => c ^ r * f₀ ω) (ht.const_mul D)).trans
      (congrArg₂ (· + ·) (lintegral_const_mul'' _ hf) (lintegral_const_mul _ ht))
  simp_rw [tsum_add, ENNReal.tsum_mul_left]
  change (∫⁻ ω, c ^ r * f₀ ω + D * t₀ ω ∂percolationMeasure L β) / _ =
    c ^ r * ((∫⁻ ω, f₀ ω ∂percolationMeasure L β) / _) +
      D * ((∫⁻ ω, t₀ ω ∂percolationMeasure L β) / _)
  rw [hi]
  simp only [div_eq_mul_inv]
  ring

theorem attachment_mean_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (m : ℕ) (h : ∀ A : Finset Site, A.Nonempty → attachRate L β m A ≤ (flowG L β)⁻¹) :
    0 ≤ volumeBiasedReal L β (finLift (attachRate L β m)) ∧
      volumeBiasedReal L β (finLift (attachRate L β m)) ≤ (flowG L β)⁻¹ := by
  have hn (ω : Config) : 0 ≤ ((cluster ω 0).encard : ℝ≥0∞).toReal *
      finLift (attachRate L β m) (cluster ω 0) :=
    mul_nonneg ENNReal.toReal_nonneg (Auxiliary280.finLift_attach_nonneg hG.le m _)
  constructor
  · exact div_nonneg (integral_nonneg hn) hχ.le
  · have hae : ∀ᵐ ω ∂percolationMeasure L β,
        finLift (attachRate L β m) (cluster ω 0) ≤ (flowG L β)⁻¹ := by
      filter_upwards [Auxiliary538.ae_all_cluster_finite hβ] with ω hω
      have hh : (hω 0).toFinset.Nonempty := ⟨0, (hω 0).mem_toFinset.mpr (mem_cluster_self ω 0)⟩
      rw [← (hω 0).coe_toFinset, finLift_coe]
      exact h _ hh
    have hI := integral_mono_of_nonneg (ae_of_all _ hn)
      ((Auxiliary49.integrable_root_card hβ).mul_const (flowG L β)⁻¹)
      (hae.mono fun ω hw => mul_le_mul_of_nonneg_left hw ENNReal.toReal_nonneg)
    rw [integral_mul_const] at hI
    have ho := Auxiliary49.volumeBiasedReal_one hβ
    simp only [volumeBiasedReal, mul_one] at ho
    calc
      _ ≤ ((∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal ∂percolationMeasure L β) *
          (flowG L β)⁻¹) / chiReal L β := div_le_div_of_nonneg_right hI hχ.le
      _ = _ := by rw [mul_comm, mul_div_assoc, ho, mul_one]

theorem attachment_bracket_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (c : ℝ) (A H : Set Site) (hA : A.Nonempty) (hdis : Disjoint A H)
    (hrow : ∀ A H : Finset Site, A.Nonempty → Disjoint A H → 0 ≤ contactLoss L β m A H) :
    ENNReal.ofReal (finLift (fun B => finLift (fun C => |attachRate L β m B - c| +
      contactLoss L β m B C) H) A) ≤ ENNReal.ofReal |finLift (attachRate L β m) A - c| +
      finLift (fun B => finLift (fun C =>
        (∑' x : Site, ENNReal.ofReal (attachWeight L B x) *
          (offMoment L β B m x - offMoment L β (B ∪ C) m x)) /
        ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * B.card)) H) A := by
  by_cases hAf : A.Finite
  · by_cases hHf : H.Finite
    · have hne : hAf.toFinset.Nonempty := by simpa [← Finset.coe_nonempty, hAf.coe_toFinset] using hA
      have hdis' : Disjoint hAf.toFinset hHf.toFinset := by
        simpa [← Finset.disjoint_coe, hAf.coe_toFinset, hHf.coe_toFinset] using hdis
      rw [← hAf.coe_toFinset, ← hHf.coe_toFinset, finLift_coe, finLift_coe, finLift_coe,
        finLift_coe, finLift_coe, ENNReal.ofReal_add (abs_nonneg _) (hrow _ _ hne hdis')]
      have hm₀ : m ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
      rw [Auxiliary282.ell_eq_ofReal hL hβ _ _ m hm₀ (volumeMoment_lt_top hβ m),
        Auxiliary282.volumeMoment_toReal_eq hβ m hm, ← mul_assoc (flowG L β)]
      have hp : 0 < flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * hAf.toFinset.card := by
        have : (0 : ℝ) < hAf.toFinset.card := by exact_mod_cast hne.card_pos
        positivity
      rw [← ENNReal.ofReal_div_of_pos hp]
      exact le_rfl
    · rw [← hAf.coe_toFinset, finLift_coe]
      simp [finLift, hHf]
  · simp [finLift, hAf]

end Auxiliary366

end Z6
