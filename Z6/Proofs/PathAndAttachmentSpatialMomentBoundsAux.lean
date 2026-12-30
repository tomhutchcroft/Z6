module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7

import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns

/-!
# Exterior kernel bounds for path and attachment spatial moments

The exterior attachment estimate uses the BK inequality for the two connections in distinct
clusters.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary581

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

private theorem norm_real_cast (r : ℝ) (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem bracket_norm_le (L : ℕ) (β : ℝ≥0)
    (f : Config → Set Site → ℂ) (g : Config → Set Site → ℝ≥0∞)
    (h : ∀ ω, ‖f ω (cluster ω 0)‖ₑ ≤ g ω (cluster ω 0)) :
    ‖rootBracketComplex L β f‖ₑ ≤ rootBracket L β g := by
  unfold rootBracketComplex rootBracket
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => ?_)
  by_cases hK : ((cluster ω 0).encard : ℝ≥0∞) = ⊤
  · simp [hK]
  · simp only [div_eq_mul_inv, eNorm_mul]
    rw [eNorm_inv (by
      apply Complex.ofReal_ne_zero.mpr
      exact (ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hK).ne'),
      norm_real_cast _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
    gcongr
    exact h ω

private theorem weighted_path_norm (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n]
    (k : Finset Site → Site → Site → ℂ) (F : Site → ℝ≥0∞) {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (hk : ∀ U b c, ‖k U b c‖ₑ ≤ a * F (c - b)) :
    ‖rootBracketComplex L β (fun ω => finLift (fun K =>
        ∑' A : {A : Fin n → Finset Site //
          (fun i => (A i : Set Site)) ∈ cycleTuples n ω K},
          ((pathWeight L A.val).toReal : ℂ) *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), k (pathUnion A.val) b c))‖ₑ ≤
      a * rootBracket L β (fun ω K =>
        ∑' A : {A : Fin n → Finset Site //
          (fun i => (A i : Set Site)) ∈ cycleTuples n ω K},
          pathWeight L A.val * ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), F (c - b)) := by
  classical
  let g := fun ω (K : Set Site) =>
    ∑' A : {A : Fin n → Finset Site // (fun i => (A i : Set Site)) ∈ cycleTuples n ω K},
      pathWeight L A.val * ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), F (c - b)
  calc
    _ ≤ rootBracket L β (fun ω K => a * g ω K) := by
      apply bracket_norm_le
      intro ω
      by_cases hK : (cluster ω 0).Finite
      · obtain ⟨K, hK'⟩ := hK.exists_finset_coe
        rw [← hK', finLift_coe]
        dsimp only [g]
        rw [← ENNReal.tsum_mul_left]
        apply tsum_of_eNorm_bounded CompleteLattice.summable.hasSum
        intro A
        rw [eNorm_mul, norm_real_cast _ ENNReal.toReal_nonneg]
        have hw := ENNReal.ofReal_toReal_le (a := pathWeight L A.val)
        calc
          _ ≤ pathWeight L A.val * (∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            a * F (c - b)) := by
              gcongr
              exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
                (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
                  hk (pathUnion A.val) b c))
          _ = a * (pathWeight L A.val * ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            F (c - b)) := by simp_rw [← Finset.mul_sum]; ring
      · simp [finLift, hK]
    _ ≤ _ := by
      unfold rootBracket
      simp_rw [mul_div_assoc]
      rw [lintegral_const_mul' _ _ ha]

private theorem tsum_subtype_le {α : Type*} (f : α → ℝ≥0∞) (s : Set α) :
    (∑' x : s, f x) ≤ ∑' x, f x := by
  rw [tsum_subtype]
  exact tsum_le_tsum fun x => Set.indicator_le_self' (fun _ _ => bot_le) x

private theorem tsum_sub_right (f : Site → ℝ≥0∞) (a : Site) :
    ∑' x, f (x - a) = ∑' x, f x :=
  (Equiv.subRight a).tsum_eq f

private theorem weighted_interaction_mass {L : ℕ} (hL : 1 ≤ L)
    (W : Site → ℝ≥0∞) (D : ℝ≥0∞)
    (hW : ∀ x, 0 < interaction L x → W x ≤ D) :
    ∑' x, ENNReal.ofReal (interaction L x) * W x ≤ D := by
  calc
    _ ≤ ∑' x, ENNReal.ofReal (interaction L x) * D := by
      refine tsum_le_tsum fun x => ?_
      by_cases hx : 0 < interaction L x
      · exact mul_le_mul_right (hW x hx) _
      · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]
    _ = D := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
        Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one, one_mul]

private theorem contact_norm (L : ℕ) (U : Finset Site) (b c : Site)
    (g : {u : Site // u ∉ U} → {v : Site // v ∉ U} → ℂ)
    (W : Site → ℝ≥0∞) {D A : ℝ≥0∞}
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * W z ≤ D)
    (hW : ∀ x y, W (x + y) ≤ W x * W y) (hWneg : ∀ z, W (-z) = W z)
    (hg : ∀ u v, ‖g u v‖ₑ ≤ A * W (v.val - u.val)) :
    ‖∑' (u : {u : Site // u ∉ U}) (v : {v : Site // v ∉ U}),
        (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * g u v‖ₑ ≤
      A * D ^ 2 * W (c - b) := by
  let J := fun z => ENNReal.ofReal (interaction L z) * W z
  have hw (u v : Site) : W (v - u) ≤ W (c - b) * (W (u - b) * W (v - c)) := by
    have he : v - u = (c - b) + ((-(u - b)) + (v - c)) := by abel
    rw [he]
    exact (hW _ _).trans (mul_le_mul' le_rfl ((hW (-(u - b)) (v - c)).trans_eq (by rw [hWneg])))
  calc
    _ ≤ ∑' (u : {u : Site // u ∉ U}) (v : {v : Site // v ∉ U}),
        A * W (c - b) * (J (u.val - b) * J (v.val - c)) := by
      refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun u =>
        tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun v => ?_
      rw [eNorm_mul, eNorm_mul, norm_real_cast _ (Bridge.interaction_nonneg L _),
        norm_real_cast _ (Bridge.interaction_nonneg L _)]
      apply (mul_le_mul' le_rfl ((hg u v).trans (mul_le_mul' le_rfl (hw u v)))).trans_eq
      dsimp [J]
      ac_rfl
    _ ≤ ∑' (u : Site) (v : Site), A * W (c - b) * (J (u - b) * J (v - c)) := by
      refine (tsum_le_tsum fun u => ?_).trans (tsum_subtype_le
        (fun u : Site => ∑' v : Site, A * W (c - b) * (J (u - b) * J (v - c))) {x | x ∉ U})
      exact tsum_subtype_le
        (fun v : Site => A * W (c - b) * (J (u.val - b) * J (v - c))) {x | x ∉ U}
    _ ≤ _ := by
      calc
        _ = A * W (c - b) * ((∑' z, J z) * ∑' z, J z) := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_left (f := fun v : Site => J (v - c)),
            tsum_sub_right J c, ENNReal.tsum_mul_right (f := fun u : Site => A * W (c - b) * J (u - b)),
            ENNReal.tsum_mul_left (f := fun u : Site => J (u - b)), tsum_sub_right J b]
        _ ≤ A * W (c - b) * (D * D) := mul_le_mul' le_rfl (mul_le_mul' hJ hJ)
        _ = _ := by ring

private theorem deficit_norm (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v : Site)
    (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z)
    (W : Site → ℝ≥0∞) (hW0 : W = fun z => ENNReal.ofReal (w z))
    (hW : ∀ x y, W (x + y) ≤ W x * W y) (hWneg : ∀ z, W (-z) = W z)
    {S : ℝ≥0∞} (hS : ∑' z, twoPoint L β z * W z ≤ S) :
    ‖∑' (z : Site) (y : Site), (w (y - z) : ℂ) * (vertexDeficit L β U u z v y : ℂ)‖ₑ ≤
      S ^ 2 * W (v - u) := by
  let T := fun z => twoPoint L β z * W z
  have hp (z y : Site) : ENNReal.ofReal (vertexDeficit L β U u z v y) ≤
      twoPoint L β (z - u) * twoPoint L β (y - v) := by
    unfold vertexDeficit
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      (Auxiliary730.twoPointOff_ne_top L β U u z) (Auxiliary730.twoPointOff_ne_top L β U v y))]
    exact mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β U u z)
      (Auxiliary227.twoPointOff_le_twoPoint L β U v y)
  calc
    _ ≤ ∑' (z : Site) (y : Site), W (v - u) * (T (z - u) * T (y - v)) := by
      refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun z =>
        tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun y => ?_
      rw [eNorm_mul, norm_real_cast _ (hw _), norm_real_cast _ (Auxiliary47.vertexDeficit_nonneg L β U u z v y)]
      have h₁ : W (y - z) ≤ W (v - u) * (W (z - u) * W (y - v)) := by
        have he : y - z = (v - u) + ((-(z - u)) + (y - v)) := by abel
        rw [he]
        exact (hW _ _).trans (mul_le_mul' le_rfl ((hW (-(z - u)) (y - v)).trans_eq (by rw [hWneg])))
      calc
        _ ≤ (W (v - u) * (W (z - u) * W (y - v))) *
            (twoPoint L β (z - u) * twoPoint L β (y - v)) := by
          rw [← congrFun hW0 (y - z)]
          exact mul_le_mul' h₁ (hp z y)
        _ = _ := by unfold T; ac_rfl
    _ ≤ _ := by
      calc
        _ = W (v - u) * ((∑' z, T z) * ∑' z, T z) := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_left (f := fun y : Site => T (y - v)),
            tsum_sub_right T v, ENNReal.tsum_mul_right (f := fun z : Site => W (v - u) * T (z - u)),
            ENNReal.tsum_mul_left (f := fun z : Site => T (z - u)), tsum_sub_right T u]
        _ ≤ W (v - u) * (S * S) := mul_le_mul' le_rfl (mul_le_mul' hS hS)
        _ = _ := by ring

private theorem attach_sink_bound (L : ℕ) (β : ℝ≥0) (U A : Finset Site) (v q : Site)
    (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z) (W : Site → ℝ≥0∞)
    (hW0 : W = fun z => ENNReal.ofReal (w z))
    (hW : ∀ x y, W (x + y) ≤ W x * W y)
    {S : ℝ≥0∞} (hS : ∑' z, twoPoint L β z * W z ≤ S) :
    ‖∑' y : Site, (w (y - q) : ℂ) * (((twoPointOff L β U v y).toReal -
      (twoPointOff L β (U ∪ A) v y).toReal : ℝ) : ℂ)‖ₑ ≤ S * W (v - q) := by
  calc
    _ ≤ ∑' y : Site, W (v - q) * (twoPoint L β (y - v) * W (y - v)) := by
      refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun y => ?_
      have h₀ : 0 ≤ (twoPointOff L β U v y).toReal -
          (twoPointOff L β (U ∪ A) v y).toReal :=
        sub_nonneg.mpr (ENNReal.toReal_mono (Auxiliary730.twoPointOff_ne_top L β U v y)
          (Auxiliary558.twoPointOff_union_le L β U A v y))
      rw [eNorm_mul, norm_real_cast _ (hw _), norm_real_cast _ h₀, ← congrFun hW0 (y - q)]
      have ht : ENNReal.ofReal ((twoPointOff L β U v y).toReal -
          (twoPointOff L β (U ∪ A) v y).toReal) ≤ twoPoint L β (y - v) :=
        (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
          (ENNReal.ofReal_toReal_le.trans (Auxiliary227.twoPointOff_le_twoPoint L β U v y))
      have hd : y - q = (v - q) + (y - v) := by abel
      exact (mul_le_mul' (hd ▸ hW (v - q) (y - v)) ht).trans_eq (by ac_rfl)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, tsum_sub_right (fun z => twoPoint L β z * W z) v]
      exact (mul_le_mul' le_rfl hS).trans_eq (mul_comm _ _)

private theorem attach_pointwise (L : ℕ) (β : ℝ≥0) (U : Finset Site) (ω : Config)
    (u v : {x : Site // x ∉ U}) (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z)
    (W : Site → ℝ≥0∞) (hW0 : W = fun z => ENNReal.ofReal (w z))
    (hW : ∀ x y, W (x + y) ≤ W x * W y) (hWneg : ∀ x, W (-x) = W x)
    {S : ℝ≥0∞} (hS : ∑' z, twoPoint L β z * W z ≤ S) :
    ‖labelledRootAttachment L β U ω u v (fun z => (w z : ℂ))‖ₑ ≤
      S * W (v.val - u.val) * ∑' a : Site, ∑' d : Site, ∑' q : Site,
        (ENNReal.ofReal (interaction L (d - a)) * W (d - a) * W (a - u.val) * W (q - d)) *
        (if a ∈ clusterOff U ω u ∧ q ∈ clusterOff U ω d ∧ d ∉ clusterOff U ω u then 1 else 0) := by
  classical
  let K := clusterOff U ω u
  by_cases hK : K.Finite
  · obtain ⟨A, hA⟩ := hK.exists_finset_coe
    let J := fun z => ENNReal.ofReal (interaction L z) * W z
    have hmass (C : Set Site) :
        ‖finLift (fun B => ∑ q ∈ B, ∑' y : Site, (w (y - q) : ℂ) *
          (((twoPointOff L β U v y).toReal - (twoPointOff L β (U ∪ A) v y).toReal : ℝ) : ℂ)) C‖ₑ ≤
        ∑' q : C, S * W (v.val - q.val) := by
      by_cases hC : C.Finite
      · obtain ⟨B, rfl⟩ := hC.exists_finset_coe
        rw [finLift_coe, show (∑' q : (B : Set Site), S * W (v.val - q.val)) =
          ∑ q ∈ B, S * W (v.val - q) from Finset.tsum_subtype B (fun q : Site => S * W (v.val - q))]
        exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
          attach_sink_bound L β U A v q w hw W hW0 hW hS)
      · simp [finLift, hC]
    have hsplit (a d q : Site) : W (v.val - q) ≤
        W (v.val - u.val) * (W (d - a) * W (a - u.val) * W (q - d)) := by
      have he : v.val - q = (v.val - u.val) + (-((d - a) + (a - u.val)) + -(q - d)) := by abel
      rw [he]
      refine (hW _ _).trans (mul_le_mul' le_rfl ?_)
      refine (hW (-((d - a) + (a - u.val))) (-(q - d))).trans ?_
      rw [hWneg, hWneg]
      exact mul_le_mul' (hW _ _) le_rfl
    let body := fun (C : Set Site) (a d : Site) =>
      ∑' q : C, J (d - a) * W (a - u.val) * W (q.val - d)
    let H := fun (a d q : Site) => J (d - a) * W (a - u.val) * W (q - d)
    have hfirst :
        ‖labelledRootAttachment L β U ω u v (fun z => (w z : ℂ))‖ₑ ≤
          S * W (v.val - u.val) *
          ∑ a ∈ A, ∑' C : clustersOff U ω,
            if C.val ≠ (A : Set Site) then ∑' d : C.val, body C.val a d else 0 := by
      unfold labelledRootAttachment
      rw [← show (A : Set Site) = clusterOff U ω u from hA, finLift_coe, Finset.mul_sum]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      let idx := {C : Set Site // C ∈ clustersOff U ω ∧ C ≠ (A : Set Site)}
      calc
        _ ≤ ∑' C : idx, ∑ a ∈ A, S * W (v.val - u.val) * ∑' d : C.val, body C.val a d := by
          refine tsum_of_eNorm_bounded CompleteLattice.summable.hasSum fun C => ?_
          rw [eNorm_mul, norm_real_cast _ ENNReal.toReal_nonneg]
          refine (mul_le_mul' ENNReal.ofReal_toReal_le (hmass C.val)).trans ?_
          unfold mergeRate
          rw [show (∑' a : (A : Set Site), ∑' d : C.val, ENNReal.ofReal (interaction L (d.val - a.val))) =
            ∑ a ∈ A, ∑' d : C.val, ENNReal.ofReal (interaction L (d.val - a)) from
            Finset.tsum_subtype A (fun a : Site =>
              ∑' d : C.val, ENNReal.ofReal (interaction L (d.val - a))), Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← ENNReal.tsum_mul_right]
          simp_rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun d => ?_
          unfold body
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun q => ?_
          have ha := hsplit a d q
          unfold J
          calc
            _ ≤ ENNReal.ofReal (interaction L (d.val - a)) *
                (S * (W (v.val - u.val) *
                  (W (d.val - a) * W (a - u.val) * W (q.val - d.val)))) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl ha)
            _ = _ := by ring
        _ ≤ _ := by
          let f := fun C : clustersOff U ω => ∑ a ∈ A,
            if C.val ≠ (A : Set Site) then
              S * W (v.val - u.val) * ∑' d : C.val, body C.val a d else 0
          let e : idx ↪ clustersOff U ω :=
            ⟨fun C => ⟨C.val, C.property.1⟩, fun _ _ h => Subtype.ext (congrArg (fun C : clustersOff U ω => C.val) h)⟩
          calc
            _ = ∑' C : idx, f (e C) := by
              refine tsum_congr fun C => Finset.sum_congr rfl fun a _ => ?_
              exact (ite_eq_left C.property.2).symm
            _ ≤ ∑' C, f C := tsum_comp_le_tsum_of_injective e.injective f
            _ = _ := by
              unfold f
              refine tsum_congr fun C => Finset.sum_congr rfl fun a _ => ?_
              split_ifs <;> simp_all
    refine hfirst.trans (mul_le_mul' le_rfl ?_)
    rw [← Finset.tsum_subtype A (fun a : Site => ∑' C : clustersOff U ω,
      if C.val ≠ (A : Set Site) then ∑' d : C.val, body C.val a d else 0)]
    refine le_trans (b := ∑' a : (A : Set Site), ∑' d : Site, ∑' q : Site,
      H a d q * (if a.val ∈ K ∧ q ∈ clusterOff U ω d ∧ d ∉ K then 1 else 0))
      (tsum_le_tsum fun a => ?_) (tsum_subtype_le (fun a : Site => ∑' d : Site, ∑' q : Site,
        H a d q * (if a ∈ K ∧ q ∈ clusterOff U ω d ∧ d ∉ K then 1 else 0)) (A : Set Site))
    rw [show (∑' C : clustersOff U ω,
        if C.val ≠ (A : Set Site) then ∑' d : C.val, body C.val a d else 0) =
        ∑' C : clustersOff U ω, ∑' d : C.val,
          if C.val ≠ (A : Set Site) then body C.val a d else 0 from by
      refine tsum_congr fun C => ?_
      split_ifs <;> simp_all]
    rw [Auxiliary49.tsum_clustersOff_vertices U ω
      (fun C d => if C ≠ (A : Set Site) then body C a d else 0)]
    refine (tsum_le_tsum fun (d : {d : Site // d ∉ U}) => ?_).trans
      (tsum_subtype_le (fun d : Site => ∑' q : Site,
        H a d q * (if a.val ∈ K ∧ q ∈ clusterOff U ω d ∧ d ∉ K then 1 else 0)) {d | d ∉ U})
    have ha : a.val ∈ K := hA ▸ a.property
    have hd := clusterOff_of_notMem d.property ω
    have hdK : cluster (closeAt U ω) d = (A : Set Site) ↔ d.val ∈ K := by
      rw [hA, show K = cluster (closeAt U ω) u from clusterOff_of_notMem u.property ω]
      exact ⟨fun h => h ▸ mem_cluster_self _ _, cluster_eq_of_mem⟩
    by_cases hd' : d.val ∈ K
    · simp [hdK.mpr hd', hd']
    · rw [ite_eq_left (mt hdK.mp hd')]
      unfold body H
      simp only [ha, hd', not_false_eq_true, and_true, true_and, hd, mul_ite, mul_one, mul_zero]
      exact (tsum_subtype (cluster (closeAt U ω) d) (H a d)).le
  · simp [labelledRootAttachment, finLift, show ¬ (clusterOff U ω u).Finite from hK]

private theorem attachment_norm (L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (u v : {x : Site // x ∉ U}) (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z)
    (W : Site → ℝ≥0∞) (hW0 : W = fun z => ENNReal.ofReal (w z))
    (hW : ∀ x y, W (x + y) ≤ W x * W y) (hWneg : ∀ x, W (-x) = W x)
    {S D : ℝ≥0∞} (hS : ∑' z, twoPoint L β z * W z ≤ S)
    (hJ : ∑' z, ENNReal.ofReal (interaction L z) * W z ≤ D)
    (hSfin : S ≠ ⊤) (hWfin : ∀ z, W z ≠ ⊤) :
    ‖∫ ω, labelledRootAttachment L β U ω u v (fun z => (w z : ℂ))
      ∂percolationMeasure L β‖ₑ ≤ S ^ 3 * D * W (v.val - u.val) := by
  classical
  let J := fun z => ENNReal.ofReal (interaction L z) * W z
  let T := fun z => twoPoint L β z * W z
  let h := fun (a d q : Site) => J (d - a) * W (a - u.val) * W (q - d)
  let E := fun (a d q : Site) => {ω : Config |
    a ∈ clusterOff U ω u ∧ q ∈ clusterOff U ω d ∧ d ∉ clusterOff U ω u}
  have hE (a d q : Site) : MeasurableSet (E a d q) :=
    ((Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem a)).inter
      (((Auxiliary47.measurable_clusterOff' U d) (measurableSet_mem q)).inter
        ((Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem d)).compl)
  let I := fun (a d q : Site) (ω : Config) => (E a d q).indicator (fun _ => h a d q) ω
  have hi (a d q : Site) : Measurable (I a d q) := measurable_const.indicator (hE a d q)
  have hprod (a d q : Site) : (∫⁻ ω, I a d q ω ∂percolationMeasure L β) ≤
      T (a - u.val) * (J (d - a) * T (q - d)) := by
    dsimp only [I]
    rw [lintegral_indicator_const (hE a d q)]
    have hp := (Auxiliary47.marked_pair_le_product L β U u a d q).trans
      (mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β U u a)
        (Auxiliary227.twoPointOff_le_twoPoint L β U d q))
    exact (mul_le_mul' le_rfl hp).trans_eq (by unfold T h; ac_rfl)
  have hrow : (∫⁻ ω, ∑' (a : Site) (d : Site) (q : Site), I a d q ω
      ∂percolationMeasure L β) ≤ S * (D * S) := by
    rw [lintegral_tsum fun a => (Measurable.tsum fun d =>
      Measurable.tsum (hi a d)).aemeasurable]
    simp_rw [lintegral_tsum fun d => (Measurable.tsum (hi _ d)).aemeasurable,
      lintegral_tsum fun q => (hi _ _ q).aemeasurable]
    refine (tsum_le_tsum fun a => tsum_le_tsum fun d => tsum_le_tsum fun q =>
      hprod a d q).trans ?_
    have hq (a d : Site) : (∑' q : Site, T (a - u.val) * (J (d - a) * T (q - d))) =
        T (a - u.val) * (J (d - a) * ∑' q, T q) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_sub_right T]
    have hd (a : Site) : (∑' d : Site, T (a - u.val) * (J (d - a) * ∑' q, T q)) =
        T (a - u.val) * ((∑' d, J d) * ∑' q, T q) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_sub_right J]
    simp_rw [hq, hd]
    rw [ENNReal.tsum_mul_right, tsum_sub_right T]
    exact mul_le_mul' hS (mul_le_mul' hJ hS)
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  calc
    _ ≤ ∫⁻ ω, S * W (v.val - u.val) * ∑' (a : Site) (d : Site) (q : Site), I a d q ω
        ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      simpa only [I, Set.indicator_apply, E, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, h, J]
        using attach_pointwise L β U ω u v w hw W hW0 hW hWneg hS
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hSfin (hWfin _))]
      exact (mul_le_mul' le_rfl hrow).trans_eq (by ring)

private theorem seed_norm (L : ℕ) (β : ℝ≥0) (w : Site → ℝ)
    (W : Site → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ∀ U b c, ‖∑' (u : {u : Site // u ∉ U}) (v : {v : Site // v ∉ U}),
      (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) *
        ∫ ω, labelledRootAttachment L β U ω u v (fun z => (w z : ℂ))
          ∂percolationMeasure L β‖ₑ ≤ a * W (c - b)) :
    ‖labelledAttachmentX L β (fun z => (w z : ℂ)) (fun _ => 1)‖ₑ ≤
      a * rootBracket L β (fun _ K => finLift
        (fun F => ∑ b ∈ F, ∑ c ∈ F, W (c - b)) K) := by
  unfold labelledAttachmentX
  calc
    _ ≤ rootBracket L β (fun _ K => a * finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, W (c - b)) K) := by
      apply bracket_norm_le
      intro ω
      by_cases hK : (cluster ω 0).Finite
      · obtain ⟨K, hK'⟩ := hK.exists_finset_coe
        rw [← hK', finLift_coe, finLift_coe, Finset.mul_sum]
        exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
          rw [Finset.mul_sum]
          exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
            simpa only [one_mul] using h K b c))
      · simp [finLift, hK]
    _ ≤ _ := by
      unfold rootBracket
      simp_rw [mul_div_assoc]
      rw [lintegral_const_mul' _ _ ha]

private theorem re_le_of_norm_le {z : ℂ} {R : ℝ} (h : ‖z‖ₑ ≤ ENNReal.ofReal R)
    (hR : 0 ≤ R) : z.re ≤ R := by
  apply (Complex.re_le_norm z).trans
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg z), ENNReal.toReal_ofReal hR]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- The three exterior estimates with the common weighted path kernel supplied. -/
theorem exterior_bounds (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (n : ℕ) [NeZero n]
    (G χ B Cw Cd Cr : ℝ) (hG : 0 < G) (hχ : 0 < χ) (hB : 0 < B)
    (hCw : 0 < Cw) (hCd : 0 < Cd) (hCr : 0 < Cr)
    (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z) (hwn : ∀ z, w (-z) = w z)
    (hadd : ∀ x y, w (x + y) ≤ w x * w y)
    (hjBound : ∀ z, 0 < interaction L z → w z ≤ Cd)
    (hmass : (∑' z, twoPoint L β z * ENNReal.ofReal (w z)) ≤ ENNReal.ofReal (Cw * χ))
    (hkernel : rootBracket L β (fun ω A =>
      ∑' F : {F : Fin n → Finset Site // (fun i => (F i : Set Site)) ∈ cycleTuples n ω A},
        pathWeight L F.val * ∑ b ∈ F.val 0, ∑ c ∈ F.val (Fin.rev 0), ENNReal.ofReal (w (c - b))) ≤
      ENNReal.ofReal ((G * χ) ^ (n - 1) * (Cr * χ * B ^ (n - 1))))
    (hseed : n = 1 → rootBracket L β (fun _ K =>
      finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (w (c - b))) K) ≤ ENNReal.ofReal (Cr * χ)) :
    let C := (Cw ^ 2 * Cd ^ 2 + 2 * (Cw ^ 3 * Cd ^ 3) + 1) * Cr
    let Shape := Finset Site
    let Tuple := Fin n → Shape
    let Test := Site → ℂ
    let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
    let one : LabelWeight := fun _ _ _ _ => 1
    let U := fun A : Tuple => pathUnion A
    let path := fun (w : LabelWeight)
        (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
      rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            (w η A.val b c : ℂ) *
            ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
              (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
    let D := fun (f : Test) (U : Shape) (u v : Site) =>
      ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
    let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
    let X := fun (w : LabelWeight) (f : Test) =>
      path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
    let Y := fun (w : LabelWeight) (f : Test) =>
      path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
        (fun z => f (-z)) ∂percolationMeasure L β
    let weight := fun z => (w z : ℂ)
    (H one weight).re ≤ C * χ ^ (n + 2) * G ^ (n - 1) * B ^ (n - 1) ∧
    (X one weight + Y one weight).re ≤ C * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) ∧
    (n = 1 →
      (labelledAttachmentX L β weight (fun _ => 1) +
        labelledAttachmentY L β weight (fun _ => 1)).re ≤ C * χ ^ 4) := by
  intro C Shape Tuple Test LabelWeight one U path D H X Y weight
  let m := n - 1
  let W := fun z => ENNReal.ofReal (w z)
  let Ch := Cw ^ 2 * Cd ^ 2
  let Cx := Cw ^ 3 * Cd ^ 3
  have hCh : 0 < Ch := by dsimp [Ch]; positivity
  have hCx : 0 < Cx := by dsimp [Cx]; positivity
  have hWadd (x y : Site) : W (x + y) ≤ W x * W y := by
    dsimp only [W]
    rw [← ENNReal.ofReal_mul (hw x)]
    exact ENNReal.ofReal_le_ofReal (hadd x y)
  have hWneg (z : Site) : W (-z) = W z := congrArg ENNReal.ofReal (hwn z)
  have hWfin (z : Site) : W z ≠ ⊤ := ENNReal.ofReal_ne_top
  let kernel := rootBracket L β (fun ω A =>
    ∑' F : {F : Tuple // (fun i => (F i : Set Site)) ∈ cycleTuples n ω A},
      pathWeight L F.val * ∑ b ∈ F.val 0, ∑ c ∈ F.val (Fin.rev 0), W (c - b))
  let S := ENNReal.ofReal (Cw * χ)
  let J := ENNReal.ofReal Cd
  let P := (G * χ) ^ m * (Cr * χ * B ^ m)
  have hJ := Auxiliary581.weighted_interaction_mass hL W J
    (fun z hz => ENNReal.ofReal_le_ofReal (hjBound z hz))
  have hdef (F : Shape) (b c : Site) :
      ‖∑' (u : {u : Site // u ∉ F}) (v : {v : Site // v ∉ F}),
        (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * D weight F u v‖ₑ ≤
      ENNReal.ofReal (Ch * χ ^ 2) * W (c - b) := by
    have hbnd := Auxiliary581.contact_norm L F b c (fun u v => D weight F u v) W (D := J)
      (A := S ^ 2) hJ hWadd hWneg
      (fun u v => Auxiliary581.deficit_norm L β F u v w hw W rfl hWadd hWneg hmass)
    have hc : (S ^ 2 * J ^ 2) = ENNReal.ofReal (Ch * χ ^ 2) := by
      unfold Ch S J
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hCd.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact hbnd.trans_eq (congrArg (fun k => k * W (c - b)) hc)
  let attach := fun (F : Shape) (u v : {z : Site // z ∉ F}) =>
    ∫ ω, labelledRootAttachment L β F ω u v weight ∂percolationMeasure L β
  have hatt (F : Shape) (u v : {z : Site // z ∉ F}) :
      ‖attach F u v‖ₑ ≤ S ^ 3 * J * W (v.val - u.val) :=
    Auxiliary581.attachment_norm L β F u v w hw W rfl hWadd hWneg hmass hJ ENNReal.ofReal_ne_top hWfin
  have hreverse (F : Shape) (u v : {z : Site // z ∉ F}) :
      ‖attach F v u‖ₑ ≤ S ^ 3 * J * W (v.val - u.val) := by
    have he : W (u.val - v.val) = W (v.val - u.val) :=
      (congrArg W (neg_sub v.val u.val).symm).trans (hWneg _)
    simpa only [he] using hatt F v u
  have hconst : (S ^ 3 * J) * J ^ 2 = ENNReal.ofReal (Cx * χ ^ 3) := by
    unfold S J Cx
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hCd.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hattach (F : Shape) (b c : Site) :
      ‖∑' (u : {u : Site // u ∉ F}) (v : {v : Site // v ∉ F}),
        (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * attach F u v‖ₑ ≤
      ENNReal.ofReal (Cx * χ ^ 3) * W (c - b) := by
    rw [← hconst]
    exact Auxiliary581.contact_norm L F b c (attach F) W hJ hWadd hWneg (hatt F)
  have hflip (F : Shape) (b c : Site) :
      ‖∑' (u : {u : Site // u ∉ F}) (v : {v : Site // v ∉ F}),
        (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * attach F v u‖ₑ ≤
      ENNReal.ofReal (Cx * χ ^ 3) * W (c - b) := by
    rw [← hconst]
    exact Auxiliary581.contact_norm L F b c (fun u v => attach F v u) W hJ hWadd hWneg (hreverse F)
  have heven : (fun z => weight (-z)) = weight := by
    funext z
    exact congrArg (fun t : ℝ => (t : ℂ)) (hwn z)
  have hnorm {z : ℂ} {A : ℝ} (hA : 0 ≤ A) (hz : ‖z‖ₑ ≤ ENNReal.ofReal A * kernel) :
      z.re ≤ A * P := by
    apply Auxiliary581.re_le_of_norm_le _ (by positivity)
    exact (hz.trans (mul_le_mul' le_rfl hkernel)).trans_eq (ENNReal.ofReal_mul hA).symm
  have hH : (H one weight).re ≤ Ch * χ ^ 2 * P := by
    refine hnorm (by positivity) ?_
    simpa only [H, path, one, NNReal.coe_one, Complex.ofReal_one, one_mul, U, kernel] using
      Auxiliary581.weighted_path_norm L β n _ W ENNReal.ofReal_ne_top hdef
  have hX : (X one weight).re ≤ Cx * χ ^ 3 * P := by
    refine hnorm (by positivity) ?_
    simpa only [X, path, one, NNReal.coe_one, Complex.ofReal_one, one_mul, U, attach, kernel] using
      Auxiliary581.weighted_path_norm L β n _ W ENNReal.ofReal_ne_top hattach
  have hY : (Y one weight).re ≤ Cx * χ ^ 3 * P := by
    refine hnorm (by positivity) ?_
    simpa only [Y, path, one, NNReal.coe_one, Complex.ofReal_one, one_mul, U, heven, attach, kernel] using
      Auxiliary581.weighted_path_norm L β n _ W ENNReal.ofReal_ne_top hflip
  have hn : n = m + 1 := by dsimp [m]; have := NeZero.ne n; omega
  have he2 : χ ^ (n + 2) = χ ^ 2 * (χ ^ m * χ) := by rw [hn, pow_add, pow_add, pow_one]; ring
  have he3 : χ ^ (n + 3) = χ ^ 3 * (χ ^ m * χ) := by rw [hn, pow_add, pow_add, pow_one]; ring
  refine ⟨hH.trans ?_, ?_, ?_⟩
  · rw [he2]
    unfold P
    rw [mul_pow]
    have hC : Ch ≤ Ch + 2 * Cx + 1 := by linarith
    calc
      _ = Ch * Cr * (χ ^ 2 * (χ ^ m * χ) * G ^ m * B ^ m) := by ring
      _ ≤ (Ch + 2 * Cx + 1) * Cr * (χ ^ 2 * (χ ^ m * χ) * G ^ m * B ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hCr.le) (by positivity)
      _ = _ := by change _ = (Ch + 2 * Cx + 1) * Cr * (χ ^ 2 * (χ ^ m * χ)) * G ^ m * B ^ m; ring
  · rw [Complex.add_re, he3]
    refine (add_le_add hX hY).trans ?_
    unfold P
    rw [mul_pow]
    have hC : 2 * Cx ≤ Ch + 2 * Cx + 1 := by linarith
    calc
      _ = 2 * Cx * Cr * (χ ^ 3 * (χ ^ m * χ) * G ^ m * B ^ m) := by ring
      _ ≤ (Ch + 2 * Cx + 1) * Cr * (χ ^ 3 * (χ ^ m * χ) * G ^ m * B ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hCr.le) (by positivity)
      _ = _ := by change _ = (Ch + 2 * Cx + 1) * Cr * (χ ^ 3 * (χ ^ m * χ)) * G ^ m * B ^ m; ring
  · intro hn1
    have hseedMass' := hseed hn1
    have hx := Auxiliary581.seed_norm L β w W ENNReal.ofReal_ne_top hattach
    have hx' : (labelledAttachmentX L β weight (fun _ => 1)).re ≤ Cx * χ ^ 3 * (Cr * χ) :=
      Auxiliary581.re_le_of_norm_le ((hx.trans (mul_le_mul' le_rfl hseedMass')).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm) (by positivity)
    rw [labelledAttachmentY, heven, Complex.add_re]
    refine (add_le_add hx' hx').trans ?_
    have hC : 2 * Cx ≤ Ch + 2 * Cx + 1 := by linarith
    calc
      _ = 2 * Cx * Cr * χ ^ 4 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hCr.le) (by positivity)

end Auxiliary581
end Z6
