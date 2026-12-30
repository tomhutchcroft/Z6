module
public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Proofs.GenuineCycleTopRankFourierProfile
import all Z6.Proofs.GenuineCycleTopRankFourierProfile
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
public import Z6.Proofs.StoppedTestedSpatialCycleCurvatureApproximationAux
import all Z6.Proofs.StoppedTestedSpatialCycleCurvatureApproximationAux
/-! # Spatial moment bounds and curvature interpolation -/
public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators
namespace Z6
namespace Auxiliary2991.StoppedTestedSpatialCycleCurvatureApproximation
open Auxiliary370 (X E Part Bdd marks disp test Tuple occ)
noncomputable section
variable {m : ℕ} [NeZero m] {i : Fin (2 * m)}
def pairRow (L : ℕ) (A F : Set X) (f : X → X → X → X → ℝ≥0∞) :=
  ∑' (v : A) (x : A) (c : F) (y : F), edgeWeight L x c * f v x c y
def pairRaw (L : ℕ) (β : ℝ≥0)
    (f : Config → Set X → Set X → X → X → X → X → ℝ≥0∞) :=
  rootBracket L β (fun ω A =>
    ∑' F : {F : Set X // F ∈ clusters ω ∧ F ≠ A}, pairRow L A F (f ω A F))
def pairQ (L : ℕ) (β : ℝ≥0)
    (f : Config → Set X → Set X → X → X → X → X → ℝ≥0∞) :=
  pairRaw L β f / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
theorem pairQ_mono {L : ℕ} {β : ℝ≥0} {g f : Config → Set X → Set X → X → X → X → X → ℝ≥0∞}
    (h : ∀ ω (A F : Set X), F ∈ clusters ω → ∀ (v x c y : X), c ∈ F → y ∈ F →
      edgeWeight L x c * f ω A F v x c y ≤ edgeWeight L x c * g ω A F v x c y) :
    pairQ L β f ≤ pairQ L β g := by
  unfold pairQ pairRaw rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
  refine ENNReal.div_le_div_right (tsum_le_tsum fun F => ?_) _
  unfold pairRow
  exact tsum_le_tsum fun v => tsum_le_tsum fun x => tsum_le_tsum fun c => tsum_le_tsum fun y =>
    h ω _ _ F.property.1 _ _ _ _ c.property y.property
theorem pairQ_mul {L : ℕ} {β : ℝ≥0}
    (f : Config → Set X → Set X → X → X → X → X → ℝ≥0∞)
    {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    pairQ L β (fun ω A F v x c y => r * f ω A F v x c y) = r * pairQ L β f := by
  simp only [pairQ, pairRaw, rootBracket, pairRow, mul_left_comm (edgeWeight L _ _) r]
  simp_rw [ENNReal.tsum_mul_left, div_eq_mul_inv, mul_assoc, lintegral_const_mul' _ _ hr]
  rw [mul_assoc]
private def doubleTest (L : ℕ) (p : ℕ → ℝ≥0∞) (f : X → ℝ≥0∞)
    (ω : Config) (B F : Set X) (v _ c y : X) : ℝ≥0∞ :=
  (∑' (x' : B) (b : F), edgeWeight L x' b * p (pivotalDist ω b c)) * f (y - v)
private theorem pairRow_double (L : ℕ) (p : ℕ → ℝ≥0∞) (f : X → ℝ≥0∞)
    (ω : Config) (B F : Shape) :
    pairRow L B F (doubleTest L p f ω B F) =
      ∑ b ∈ F, ∑ c ∈ F, p (pivotalDist ω b c) * pairWeight L B F b c f := by
  let J (c : X) := ∑ x ∈ B, edgeWeight L x c
  let S (v : X) := ∑ y ∈ F, f (y - v)
  let P (c : X) := ∑ b ∈ F, J b * p (pivotalDist ω b c)
  have hd (v x c y : X) : doubleTest L p f ω B F v x c y = P c * f (y - v) := by
    unfold doubleTest P J
    congr 1
    rw [tsum_comm, tsum_shape F (fun b => ∑' x' : (B : Set X),
      edgeWeight L x' b * p (pivotalDist ω b c))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tsum_shape B (fun x => edgeWeight L x b * p (pivotalDist ω b c)), Finset.sum_mul]
  unfold pairRow
  simp_rw [hd]
  have hf (v x c : X) :
      (∑' y : (F : Set X), edgeWeight L x c * (P c * f (y.val - v))) =
        edgeWeight L x c * (P c * S v) := by
    rw [tsum_shape F (fun y => edgeWeight L x c * (P c * f (y - v)))]
    unfold S
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hf]
  have hg (v : X) :
      (∑' (x : (B : Set X)) (c : (F : Set X)), edgeWeight L x c * (P c * S v)) =
        ∑ c ∈ F, J c * (P c * S v) := by
    rw [tsum_comm, tsum_shape F (fun c => ∑' x : (B : Set X), edgeWeight L x c * (P c * S v))]
    exact Finset.sum_congr rfl fun c _ => by
      rw [tsum_shape B (fun x => edgeWeight L x c * (P c * S v))]
      exact (Finset.sum_mul ..).symm
  simp_rw [hg]
  rw [tsum_shape B (fun v => ∑ c ∈ F, J c * (P c * S v))]
  rw [Finset.sum_comm (s := B) (t := F)]
  rw [Finset.sum_comm (s := F) (t := F) (f := fun b c =>
    p (pivotalDist ω b c) * pairWeight L B F b c f)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he (b : X) : p (pivotalDist ω b c) * pairWeight L B F b c f =
      (J c * (J b * p (pivotalDist ω b c))) * ∑ v ∈ B, S v := by
    change p (pivotalDist ω b c) * (J b * (J c * ∑ v ∈ B, S v)) = _
    ac_rfl
  simp_rw [he]
  have hF : (∑ b ∈ F, J c * (J b * p (pivotalDist ω b c))) = J c * P c := (Finset.mul_sum ..).symm
  rw [← Finset.sum_mul, hF]
  simp_rw [← mul_assoc (J c) (P c)]
  exact (Finset.mul_sum ..).symm
private theorem choose_rows {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) (f : X → ℝ≥0∞) :
    (∫⁻ ω, ∑' B : Shape, rootedWeight B *
      (∑' F : Shape, if Disjoint B F ∧ exteriorEvent B ω then
        ∑ b ∈ F, ∑ c ∈ F, if cluster ω b = (F : Set X) then
          ((pivotalDist ω b c).choose d : ℝ≥0∞) * pairWeight L B F b c f else 0
        else 0) ∂percolationMeasure L β) =
      pairRaw L β (doubleTest L (fun n => n.choose d) f) := by
  apply lintegral_congr_ae
  filter_upwards [Auxiliary538.ae_all_cluster_finite hb] with ω hω
  let B := (hω 0).toFinset
  have he : cluster ω 0 = (B : Set X) := (hω 0).coe_toFinset.symm
  have h0 : (0 : X) ∈ B := by simpa only [← Finset.mem_coe, ← he] using mem_cluster_self ω 0
  have hne (F : Shape) (hF : (F : Set X) ∈ clusters ω) :
      Disjoint B F ↔ (F : Set X) ≠ cluster ω 0 := by
    obtain ⟨b, hb⟩ := hF
    constructor
    · intro hd heq
      exact Finset.disjoint_left.mp hd h0 (show (0 : X) ∈ (F : Set X) by rw [heq]; exact mem_cluster_self _ _)
    · intro hd
      refine Finset.disjoint_left.mpr fun x hx hy => hd ?_
      exact hb.symm.trans ((cluster_eq_of_mem (hb.symm ▸ hy : x ∈ cluster ω b)).symm.trans
        (cluster_eq_of_mem (he.symm ▸ hx : x ∈ cluster ω 0)))
  let e : {F : Shape // (F : Set X) ∈ clusters ω ∧ (F : Set X) ≠ cluster ω 0} ≃
      {F : Set X // F ∈ clusters ω ∧ F ≠ cluster ω 0} :=
    Equiv.ofBijective (fun F => ⟨F.val, F.property⟩)
      ⟨fun _ _ hh => Subtype.ext (Finset.coe_injective (congrArg Subtype.val hh)), by
        intro F
        obtain ⟨x, hx⟩ := F.property.1
        let hf : F.val.Finite := hx ▸ hω x
        exact ⟨⟨hf.toFinset, hf.coe_toFinset.symm ▸ F.property⟩,
          Subtype.ext hf.coe_toFinset⟩⟩
  rw [tsum_eq_single B]
  · simp only [rootedWeight, h0, ite_true, exteriorEvent, he, and_true]
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv, mul_comm]
    congr 1
    rw [← e.tsum_eq]
    change _ = ∑' F : {F : Shape // (F : Set X) ∈ clusters ω ∧
      (F : Set X) ≠ cluster ω 0}, pairRow L B F.val (doubleTest L (fun n => n.choose d) f ω B F.val)
    let S := {F : Shape | (F : Set X) ∈ clusters ω ∧ (F : Set X) ≠ cluster ω 0}
    let ψ (F : Shape) := pairRow L B F (doubleTest L (fun n => n.choose d) f ω B F)
    have hts : (∑' F : S, ψ F.val) = ∑' F : Shape, S.indicator ψ F :=
      tsum_subtype S ψ
    change _ = ∑' F : S, ψ F.val
    rw [hts]
    refine tsum_congr fun F => ?_
    by_cases hF : F ∈ S
    · have hd := (hne F hF.1).mpr hF.2
      rw [ite_eq_left hd, Set.indicator_of_mem hF]
      change _ = pairRow L B F (doubleTest L (fun n => n.choose d) f ω B F)
      rw [pairRow_double]
      exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => by
        rw [ite_eq_left (Auxiliary556.component hF.1 hb).symm]
    · rw [Set.indicator_of_notMem hF]
      split
      next hd =>
        refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c _ => ?_
        have hne' : cluster ω b ≠ (F : Set X) := fun h =>
          hF ⟨⟨b, h⟩, (hne F ⟨b, h⟩).mp hd⟩
        rw [ite_eq_right hne']
      next _ => rfl
  · intro A ha
    have haz : ¬ exteriorEvent A ω := fun hh => ha (Finset.coe_injective (hh.symm.trans he))
    simp [haz]
private theorem cycle_switch {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : Auxiliary556.Switch L β) {d : ℕ} (h : (d + 1) + 1 = 2 * m)
    (i : Fin (2 * m)) (hi : i.val = 2 * m - 1) (f : X → ℝ≥0∞) :
    (∫⁻ ω, Auxiliary370.density L i f ω ∂percolationMeasure L β) ≤
      ENNReal.ofReal (switchingFactor L β ^ d) *
        pairRaw L β (doubleTest L (fun n => n.choose d) f) := by
  have hbij : Auxiliary556.Bijection :=
    path_contact_pivotal_subset_bijection_of_inputs (fun _ _ _ h => Z6.pivotal_path_order h)
  let post (B F : Shape) (ω : Config) :=
    if Disjoint B F ∧ exteriorEvent B ω then
      ∑ b ∈ F, ∑ c ∈ F, if cluster ω b = (F : Set X) then
        ((pivotalDist ω b c).choose d : ℝ≥0∞) * pairWeight L B F b c f else 0 else 0
  have hp B F : Measurable (post B F) :=
    Measurable.ite ((MeasurableSet.const _).inter (measurableSet_cluster_eq 0 B))
      (Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
        Measurable.ite (measurableSet_cluster_eq b F)
          (((measurable_of_countable (fun n : ℕ => (n.choose d : ℝ≥0∞))).comp
            (Auxiliary107.pivotalDist_measurable b c)).mul_const _) measurable_const)
      measurable_const
  let pre (B : Shape) (A : Fin (d + 1) → Shape) (ω : Config) :=
    if ω ∈ Auxiliary556.valid (Fin.cons B A) ∧ (0 : X) ∈ B then
      cycleWeight L (fun j => ((Fin.cons (α := fun _ => Shape) B A j : Shape) : Set X)) *
        (∑ v ∈ B, ∑ y ∈ A (Fin.last d), f (y - v)) else 0
  have hm B A : Measurable (pre B A) :=
    Measurable.ite ((Auxiliary556.valid_meas _).inter (MeasurableSet.const _))
      measurable_const measurable_const
  have he (B : Shape) (A : Fin (d + 1) → Shape) (ω : Config) :
      (if ω ∈ Auxiliary556.valid (Fin.cons B A) ∧ (0 : X) ∈ B then
        rootedWeight B * (cycleWeight L
          (fun j => ((Fin.cons (α := fun _ => Shape) B A j : Shape) : Set X)) *
            ∑ v ∈ B, ∑ y ∈ A (Fin.last d), f (y - v)) else 0) =
      rootedWeight B * pre B A ω := by unfold pre; split <;> simp_all
  simp_rw [density_cons L h i hi, he, ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun B => ((Measurable.tsum (hm B)).const_mul _).aemeasurable, ←
    choose_rows hb d f, lintegral_tsum fun B => ((Measurable.tsum (hp B)).const_mul _).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun B => ?_
  rw [lintegral_const_mul _ (Measurable.tsum (hm B)),
    lintegral_const_mul _ (Measurable.tsum (hp B)), lintegral_tsum fun A => (hm B A).aemeasurable,
    mul_left_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (switched_bound hs hbij B f) _
private theorem pivot_triangle {ω : Config} {b c y : X}
    (hy : y ∈ cluster ω b) (hc : c ∈ cluster ω b) :
    pivotalDist ω b c ≤ pivotalDist ω b y + pivotalDist ω c y := by
  have hyc : y ∈ cluster ω c := by rw [cluster_eq_of_mem hc]; exact hy
  have hsub : pivotalBonds ω b c ⊆ pivotalBonds ω b y ∪ pivotalBonds ω c y := by
    intro e he
    by_cases h : y ∈ cluster (Function.update ω e false) b
    · right
      refine ⟨he.1, hyc, fun h' => he.2.2 ?_⟩
      have hh := (mem_cluster_comm _ c y).mp h'
      rwa [cluster_eq_of_mem h] at hh
    · exact Or.inl ⟨he.1, hy, h⟩
  exact (Set.ncard_le_ncard hsub ((pivotalBonds_finite hy).union
    (pivotalBonds_finite hyc))).trans (Set.ncard_union_le _ _)
private theorem pivot_pow (d : ℕ) {n : ℝ} (hn : 0 < n) {ω : Config} {b c y : X}
    (hy : y ∈ cluster ω b) (hc : c ∈ cluster ω b) :
    ENNReal.ofReal (((pivotalDist ω b c : ℝ) / n) ^ d) ≤
      (2 : ℝ≥0∞) ^ d * (ENNReal.ofReal (((pivotalDist ω b y : ℝ) / n) ^ d) +
        ENNReal.ofReal (((pivotalDist ω c y : ℝ) / n) ^ d)) := by
  let x := (pivotalDist ω b y : ℝ) / n
  let z := (pivotalDist ω c y : ℝ) / n
  have h : (pivotalDist ω b c : ℝ) / n ≤ x + z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast pivot_triangle hy hc) hn.le
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hm : x + z ≤ 2 * max x z := by linarith [le_max_left x z, le_max_right x z]
  have hp : ((pivotalDist ω b c : ℝ) / n) ^ d ≤ 2 ^ d * (x ^ d + z ^ d) := by
    refine (pow_le_pow_left₀ (by positivity) (h.trans hm) _).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total x z with hs | hs
    · rw [max_eq_right hs]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hs]; exact le_add_of_nonneg_right (by positivity)
  exact (ENNReal.ofReal_le_ofReal hp).trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat])
private theorem pairRow_contacts (L : ℕ) (A F : Set X)
    (f : X → X → X → X → ℝ≥0∞) :
    pairRow L A F f = ∑' (v : A) (y : F) (u : A × F), edgeWeight L u.1 u.2 * f v u.1 u.2 y := by
  unfold pairRow
  refine tsum_congr fun v => ?_
  have he (x : A) :
      (∑' (c : F) (y : F), edgeWeight L x c * f v x c y) =
        ∑' (y : F) (c : F), edgeWeight L x c * f v x c y := tsum_comm
  simp_rw [he]
  rw [tsum_comm (ι := A) (ι' := F)]
  exact tsum_congr fun y => (tsum_prod' (f := fun u : A × F =>
    edgeWeight L u.1 u.2 * f v u.1 u.2 y)).symm
private theorem pairQ_double_le {L : ℕ} {β : ℝ≥0} (d : ℕ) (f : X → ℝ≥0∞)
    {n H : ℝ} (hn : 0 < n) (hH : 0 < H) :
    pairQ L β (doubleTest L (fun j => ENNReal.ofReal ((j / n) ^ d)) f) ≤
      ENNReal.ofReal (2 ^ (d + 1) * H) * pairQ L β (fun ω A F v _ c y =>
        (mergeRate L A F / ENNReal.ofReal H) *
          ENNReal.ofReal (((pivotalDist ω c y : ℝ) / n) ^ d) * f (y - v)) := by
  rw [← pairQ_mul _ ENNReal.ofReal_ne_top]
  apply ENNReal.div_le_div_right
  unfold pairRaw rootBracket
  refine lintegral_mono fun ω => ?_
  let A := cluster ω (0 : X)
  change (∑' F : {F : Set X // F ∈ clusters ω ∧ F ≠ A}, _) / _ ≤
    (∑' F : {F : Set X // F ∈ clusters ω ∧ F ≠ A}, _) / _
  refine ENNReal.div_le_div_right (tsum_le_tsum fun F => ?_) _
  simp_rw [pairRow_contacts]
  refine tsum_le_tsum fun v => tsum_le_tsum fun y => ?_
  let J (u : A × (F.val : Set X)) := edgeWeight L u.1 u.2
  let P (u : A × (F.val : Set X)) :=
    ENNReal.ofReal (((pivotalDist ω u.2 y : ℝ) / n) ^ d)
  have hJ : (∑' u, J u) = mergeRate L A F := by rw [tsum_prod']; rfl
  have hh (c : X) : (∑' (x' : A) (b : (F.val : Set X)), edgeWeight L x' b *
      ENNReal.ofReal (((pivotalDist ω b c : ℝ) / n) ^ d)) =
      ∑' w : A × (F.val : Set X), J w * ENNReal.ofReal (((pivotalDist ω w.2 c : ℝ) / n) ^ d) :=
    (tsum_prod' (f := fun w : A × (F.val : Set X) =>
      J w * ENNReal.ofReal (((pivotalDist ω w.2 c : ℝ) / n) ^ d))).symm
  have hF (u : A × (F.val : Set X)) : cluster ω (u.2 : X) = F := by
    obtain ⟨b, hb⟩ := F.property.1
    exact (cluster_eq_of_mem (hb.symm ▸ u.2.property)).trans hb
  let T := fun u w => J u * J w * P u * f (y.val - v.val)
  have hswap : (∑' u, ∑' w, T w u) = ∑' u, ∑' w, T u w := tsum_comm
  have hpoint (u w : A × (F.val : Set X)) :
      J u * (J w * ENNReal.ofReal (((pivotalDist ω w.2 u.2 : ℝ) / n) ^ d) *
        f (y.val - v.val)) ≤ (2 : ℝ≥0∞) ^ d * (T u w + T w u) := by
    have hh := pivot_pow d hn (ω := ω) (b := w.2) (c := u.2) (y := y)
      (by rw [hF w]; exact y.property) (by rw [hF w]; exact u.2.property)
    refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hh (J w)) _) (J u)).trans_eq ?_
    unfold T P
    ring
  have hlhs (u : A × (F.val : Set X)) :
      J u * doubleTest L (fun k => ENNReal.ofReal ((k / n) ^ d)) f ω A F v u.1 u.2 y =
        ∑' w : A × (F.val : Set X), J u *
          (J w * ENNReal.ofReal (((pivotalDist ω w.2 u.2 : ℝ) / n) ^ d) * f (y.val - v.val)) := by
    rw [doubleTest, hh, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  have hcancel : ENNReal.ofReal H * (mergeRate L A F / ENNReal.ofReal H) = mergeRate L A F := by
    rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hH).ne' ENNReal.ofReal_ne_top]
  change (∑' u : A × (F.val : Set X), J u *
    doubleTest L (fun k => ENNReal.ofReal ((k / n) ^ d)) f ω A F v u.1 u.2 y) ≤ _
  simp_rw [hlhs]
  refine (tsum_le_tsum fun u => tsum_le_tsum fun w => hpoint u w).trans_eq ?_
  have hT (u : A × (F.val : Set X)) : (∑' w, T u w) =
      J u * (mergeRate L A F * P u * f (y.val - v.val)) := by
    unfold T
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hJ]
    ac_rfl
  simp_rw [ENNReal.tsum_mul_left, tsum_add, hswap, hT, ENNReal.ofReal_mul
    (by positivity : (0 : ℝ) ≤ 2 ^ (d + 1)), ENNReal.ofReal_pow
      (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, pow_succ]
  simp_rw [← two_mul, ← mul_assoc]
  rw [← pow_succ]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  change _ = J u * (2 : ℝ≥0∞) ^ d * 2 * ENNReal.ofReal H *
    (mergeRate L A F / ENNReal.ofReal H) * P u * f (y.val - v.val)
  calc
    _ = J u * ((2 : ℝ≥0∞) ^ d * 2 * (mergeRate L A F * P u * f (y.val - v.val))) := by
      rw [pow_succ]; ac_rfl
    _ = J u * ((2 : ℝ≥0∞) ^ d * 2 *
        ((ENNReal.ofReal H * (mergeRate L A F / ENNReal.ofReal H)) * P u * f (y.val - v.val))) :=
      congrArg (fun r => J u * ((2 : ℝ≥0∞) ^ d * 2 * (r * P u * f (y.val - v.val)))) hcancel.symm
    _ = _ := by ac_rfl

theorem spatial_moment_le_pair {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {d : ℕ} (hd : (d + 1) + 1 = 2 * m)
    (i : Fin (2 * m)) (hi : i.val = 2 * m - 1)
    (f : X → ℝ≥0∞) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hn : 0 < clockScale L β) (hl : 0 < flowLambda L β) :
    ENNReal.ofReal (exposureUnit L β (.cycle m) (marks i))⁻¹ *
        (∫⁻ ω, Auxiliary370.density L i f ω ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 ^ (d + 1) / flowLambda L β) *
        pairQ L β (fun ω A F v _ c y =>
          (mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)) *
            ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ d) * f (y - v)) := by
  let a := switchingFactor L β
  let H := flowG L β * chiReal L β
  let base := flowG L β * chiReal L β ^ 2
  let l := flowLambda L β
  have ha : 0 < a := by
    unfold a switchingFactor
    apply div_pos (entryJ_pos hL)
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast hβ₀) (entryJ_pos hL)))
  have hH : 0 < H := mul_pos hG hχ
  have hscale : a * clockScale L β = H := by
    unfold clockScale H a
    exact mul_div_cancel₀ _ ha.ne'
  have hQ (p : ℕ → ℝ≥0∞) :
      pairRaw L β (doubleTest L p f) =
        ENNReal.ofReal base * pairQ L β (doubleTest L p f) := by
    unfold pairQ
    rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top]
  have hchoose (k : ℕ) : ENNReal.ofReal (a ^ d) * (k.choose d : ℝ≥0∞) ≤
      ENNReal.ofReal (H ^ d) * ENNReal.ofReal (((k : ℝ) / clockScale L β) ^ d) := by
    refine (mul_le_mul_right (show (k.choose d : ℝ≥0∞) ≤ ENNReal.ofReal ((k : ℝ) ^ d) by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ← Nat.cast_pow]
      exact_mod_cast Nat.choose_le_pow k d) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← ENNReal.ofReal_mul (pow_nonneg hH.le _),
      ← mul_pow, ← mul_pow, ← hscale, mul_assoc, mul_div_cancel₀ _ hn.ne']
  have hsingle :
      ENNReal.ofReal (a ^ d) * pairQ L β (doubleTest L (fun n => n.choose d) f) ≤
        ENNReal.ofReal (H ^ d) *
          pairQ L β (doubleTest L (fun n => ENNReal.ofReal ((n / clockScale L β) ^ d)) f) := by
    rw [← pairQ_mul _ ENNReal.ofReal_ne_top, ← pairQ_mul _ ENNReal.ofReal_ne_top]
    refine pairQ_mono fun ω A F _ x c y _ _ _ => mul_le_mul_right ?_ _
    unfold doubleTest
    simp_rw [← mul_assoc, ← ENNReal.tsum_mul_left, mul_left_comm (ENNReal.ofReal _) (edgeWeight L _ _)]
    exact mul_le_mul_left (tsum_le_tsum fun x' => tsum_le_tsum fun b => mul_le_mul_right (hchoose _) _) _
  have hU : exposureUnit L β (.cycle m) (marks i) = chiReal L β * H ^ (d + 2) * l := by
    unfold exposureUnit
    erw [sum_markVector [0, i]]
    simp only [ContactGraph.cycle, ite_true, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, cycleUnitU, H, l]
    rw [← hd]
    norm_num
  have hs : Auxiliary556.Switch L β := fun R hR G hG => Auxiliary652.switching_rate_identity hL hβ₀ R hR G hG
  refine (mul_le_mul_right (cycle_switch hβ hs hd i hi f) _).trans ?_
  rw [hQ, mul_left_comm (ENNReal.ofReal (a ^ d))]
  refine (mul_le_mul_right (mul_le_mul_right hsingle _) _).trans ?_
  have hb := pairQ_double_le (L := L) (β := β) d f hn hH
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hb _) _) _).trans_eq ?_
  rw [hU]
  simp only [← mul_assoc]
  congr 1
  have hUpos : 0 < chiReal L β * H ^ (d + 2) * l := by dsimp [l]; positivity
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hUpos.le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold base H l at *
  rw [pow_add]
  field_simp
end

open scoped DiscreteConvolution ComplexConjugate
private abbrev Space := EuclideanSpace ℝ (Fin 6)

private theorem characteristic_data {m : ℕ} (hm : 2 ≤ m) (μ : Measure Space)
    [IsFiniteMeasure μ] {D : ℝ} (hD : 0 ≤ D)
    (h : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * m)) ∂μ) ≤ ENNReal.ofReal D) :
    ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) (charFun μ) ∧
    (∀ w e, ‖iteratedDeriv (2 * m) (fun s : ℝ =>
      charFun μ (w + s • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ D) ∧
    (Laplacian.laplacian (charFun μ) 0).im = 0 := by
  have hi : MemLp id (↑(2 * m : ℕ)) μ := by
    have hmeas : AEStronglyMeasurable (id : Space → Space) μ := by fun_prop
    have hp : (0 : ℝ≥0∞) < ↑(2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' (ENNReal.natCast_ne_top _) hmeas]
    have hh (x : Space) :
        ‖id x‖ₑ ^ (↑(2 * m : ℕ) : ℝ≥0∞).toReal = ENNReal.ofReal (‖x‖ ^ (2 * m)) := by
      simp only [id_eq, ENNReal.toReal_natCast, ENNReal.rpow_natCast]
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hh]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hc := contDiff_charFun hi
  refine ⟨hc, ?_, ?_⟩
  · intro w e
    rw [Auxiliary861.iteratedDeriv_line _ _ _ _ hc.contDiffAt, iteratedFDeriv_charFun hi,
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hD
      ((lintegral_mono fun x => ?_).trans h))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    have hi := norm_inner_le_norm (𝕜 := ℝ) x (EuclideanSpace.single e (1 : ℝ))
    simpa using hi
  · have hi2 : MemLp id (↑(2 : ℕ)) μ :=
      hi.mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2 * m))
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 6) ℝ), Complex.im_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [iteratedFDeriv_charFun hi2, Complex.I_sq, neg_one_mul]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal]
    simp

private theorem interpolation_power (c : ℝ) (hc : 0 < c) :
    ∃ m : ℕ, 2 ≤ m ∧ c ≤ (2 * c) * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * c + 2) / c)
  refine ⟨k + 2, by omega, ?_⟩
  have hm : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hh := (div_lt_iff₀ hc).mp hk
  have hm' : 2 * c + 2 ≤ ((k + 2 : ℕ) : ℝ) * c := by
    push_cast
    nlinarith
  have hdiv : (2 * c + 2) / ((k + 2 : ℕ) : ℝ) ≤ c :=
    (div_le_iff₀ hm).2 (by simpa only [mul_comm] using hm')
  rw [add_div] at hdiv
  rw [mul_sub, mul_one, mul_one_div]
  linarith

private theorem error_power {m : ℕ} (hm : 2 ≤ m) {c A D lam : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hD : 0 < D) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (he : c ≤ (2 * c) * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ)) :
    A * lam ^ (2 * c) + (A * lam ^ (2 * c)) ^ (1 - 1 / (m : ℝ)) *
        (D * lam ^ (-2 : ℝ)) ^ (1 / (m : ℝ)) ≤
      (A + A ^ (1 - 1 / (m : ℝ)) * D ^ (1 / (m : ℝ))) * lam ^ c := by
  have hθ : 0 ≤ 1 / (m : ℝ) := by positivity
  rw [Real.mul_rpow hA.le (by positivity), Real.mul_rpow hD.le (by positivity),
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le]
  rw [mul_mul_mul_comm, ← Real.rpow_add hlam, add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by linarith)) hA.le
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_ge hlam hlam₁
    convert he using 1
    ring

private theorem compare_curvature {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (he : c ≤ (2 * c) * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ))
    {A D Dp : ℝ} (hA : 0 < A) (hD : 0 < D) (hDp : 0 < Dp) :
    ∃ C > (0 : ℝ), ∀ (μ : Measure Space) [IsFiniteMeasure μ] (P : Space → ℝ) (ξ lam : ℝ),
      0 < ξ → 0 < lam → lam ≤ 1 →
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * m)) ∂μ) ≤
        ENNReal.ofReal (D * lam ^ (-2 : ℝ) * ξ ^ (2 * m)) →
      ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) P →
      (∀ w, ‖iteratedFDeriv ℝ (2 * m) P w‖ ≤ Dp) →
      (∀ k, ‖k‖ * ξ ≤ 1 → ‖charFun μ k - (P (ξ • k) : ℂ)‖ ≤ A * lam ^ (2 * c)) →
      ContDiffAt ℝ 2 (charFun μ) 0 ∧
        ‖-Laplacian.laplacian (charFun μ) 0 / ((ξ ^ 2 : ℝ) : ℂ) +
          (Laplacian.laplacian P 0 : ℂ)‖ ≤ C * lam ^ c := by
  obtain ⟨J, hJ⟩ := Auxiliary861.core_curvature hm
  let θ := 1 / (m : ℝ)
  refine ⟨6 * |J| * (A + A ^ (1 - θ) * (D + Dp) ^ θ) + 1, by positivity, ?_⟩
  intro μ inst P ξ lam hξ hlam hlam₁ hμ hP hPd hF
  obtain ⟨hFc, hFd, hFi⟩ := characteristic_data hm μ (by positivity) hμ
  have hF2 : ContDiffAt ℝ 2 (charFun μ) 0 :=
    hFc.contDiffAt.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * m))
  refine ⟨hF2, ?_⟩
  have hnorm : ‖-Laplacian.laplacian (charFun μ) 0 / ((ξ ^ 2 : ℝ) : ℂ) +
        (Laplacian.laplacian P 0 : ℂ)‖ =
      |(Laplacian.laplacian (charFun μ) 0).re / (1 * ξ ^ 2) - Laplacian.laplacian P 0| := by
    have hreal : Laplacian.laplacian (charFun μ) 0 =
        ((Laplacian.laplacian (charFun μ) 0).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hFi)
    conv_lhs => rw [hreal, ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, neg_div, ← sub_eq_neg_add, abs_sub_comm]
    rw [one_mul]
  rw [hnorm]
  have hj := hJ (charFun μ) P ξ 1 (A * lam ^ (2 * c)) (D * lam ^ (-2 : ℝ)) Dp
    hξ (by norm_num) (by positivity) (by positivity) hDp.le
    (fun _ _ => hFc.contDiffAt) (fun _ _ => hP.contDiffAt) ?_ ?_ ?_
  · have hsum : D * lam ^ (-2 : ℝ) + Dp ≤ (D + Dp) * lam ^ (-2 : ℝ) := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hDp.le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam₁ (show (-2 : ℝ) ≤ 0 by norm_num))) _
    refine hj.trans ?_
    calc
      6 * J * (A * lam ^ (2 * c) +
          (A * lam ^ (2 * c)) ^ (1 - θ) * (D * lam ^ (-2 : ℝ) + Dp) ^ θ) ≤
        6 * |J| * (A * lam ^ (2 * c) +
          (A * lam ^ (2 * c)) ^ (1 - θ) * ((D + Dp) * lam ^ (-2 : ℝ)) ^ θ) := by
        dsimp only [θ]
        have hJle : 6 * J ≤ 6 * |J| := by linarith [le_abs_self J]
        refine (mul_le_mul_of_nonneg_right hJle ?_).trans ?_
        · positivity
        · exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (z := 1 / (m : ℝ)) (by positivity) hsum (by positivity))
            (show 0 ≤ (A * lam ^ (2 * c)) ^ (1 - 1 / (m : ℝ)) by positivity)) _) (by positivity)
      _ ≤ 6 * |J| * ((A + A ^ (1 - θ) * (D + Dp) ^ θ) * lam ^ c) :=
        mul_le_mul_of_nonneg_left (error_power hm hc hA (by positivity) hlam hlam₁ he) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith
  · intro w hw
    have hs : ξ • (ξ⁻¹ • w) = w := smul_inv_smul₀ hξ.ne' w
    have wh : ‖ξ⁻¹ • w‖ * ξ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le), mul_comm _ ξ,
        ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
      exact hw
    simpa only [Complex.ofReal_one, div_one, hs] using hF _ wh
  · intro w _ e
    simpa only [mul_one] using hFd (ξ⁻¹ • w) e
  · intro w _ e
    rw [← Real.norm_eq_abs, Auxiliary861.iteratedDeriv_line _ _ _ _ hP.contDiffAt]
    exact ((ContinuousMultilinearMap.le_opNorm _ _).trans (by simp)).trans (hPd w)

end Auxiliary2991.StoppedTestedSpatialCycleCurvatureApproximation
end Z6
