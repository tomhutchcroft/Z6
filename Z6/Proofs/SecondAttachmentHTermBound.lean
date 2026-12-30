module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.EntryInitialVolumeDriftAux2
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Second attachment variance, the linear deletion terms

Condition on the root cluster and exchange the endpoints in the two opposite-end terms. All
estimates of real integrals use extended norms, so no finiteness of the pair terms is required.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary913

private abbrev Site := Fin 6 → ℤ
private abbrev Block := Finset Site

variable {L : ℕ} {β : ℝ≥0}

private theorem scale_pos (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < flowG L β * (volumeSecondMoment L β).toReal := by
  rw [volumeSecondMoment_toReal_eq hβ]
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  exact mul_pos (Auxiliary243.flowG_pos hL hβ) (mul_pos (chiReal_pos hb)
    (zero_lt_one.trans_le (one_le_zetaReal hb)))

private theorem centred_score (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Block) :
    (attachMoment L β A 2).toReal -
      clusterAverageReal L β (finLift fun B => (B.card : ℝ) * (attachMoment L β B 2).toReal) /
        chiReal L β * A.card =
      flowG L β * (volumeSecondMoment L β).toReal * A.card * centredD2 L β A := by
  let k := flowG L β * (volumeSecondMoment L β).toReal
  have hk : 0 < k := scale_pos hL hβ
  have hS (B : Block) : (attachMoment L β B 2).toReal =
      k * ((B.card : ℝ) * attachRate L β 2 B) := by
    rw [Auxiliary520.cardinal_mul_attachRate_two hL hβ B, volumeMoment_two]
    exact (mul_div_cancel₀ _ hk.ne').symm
  have hav : clusterAverageReal L β
      (finLift fun B => (B.card : ℝ) * (attachMoment L β B 2).toReal) / chiReal L β =
      k * volumeBiasedReal L β (finLift (attachRate L β 2)) := by
    unfold clusterAverageReal volumeBiasedReal
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    obtain ⟨B, hB⟩ := (hω 0).exists_finset_coe
    have hb : (B.card : ℝ) ≠ 0 := by
      have hp := Finset.card_pos.mpr (show B.Nonempty from
        ⟨0, Finset.mem_coe.mp (hB.symm ▸ mem_cluster_self ω 0)⟩)
      positivity
    rw [← hB, finLift_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, mul_div_cancel_left₀ _ hb, hS]
  rw [hav, hS, centredD2]
  dsimp only [k]
  ring

private theorem centred_image (L : ℕ) (β : ℝ≥0) (z : Site) (C : Set Site) :
    finLift (centredD2 L β) ((· + z) '' C) = finLift (centredD2 L β) C := by
  by_cases h : C.Finite
  · obtain ⟨A, rfl⟩ := h.exists_finset_coe
    have hS : attachMoment L β (A.image (· + z)) 2 = attachMoment L β A 2 := by
      let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
        (q := fun x => x ∉ A.image (· + z)) (by
          intro x
          simp only [Equiv.coe_addRight, Finset.mem_image,
            add_left_inj, exists_eq_right])
      unfold attachMoment
      rw [← e.tsum_eq]
      refine tsum_congr fun x => ?_
      change ENNReal.ofReal (attachWeight L (A.image (· + z)) (x.val + z)) *
        offMoment L β (A.image (· + z)) 2 (x.val + z) = _
      rw [Auxiliary276.attachWeight_image, Auxiliary276.offMoment_image]
    rw [← Finset.coe_image, finLift_coe, finLift_coe]
    simp only [centredD2, attachRate, hS, Finset.card_image_of_injective _ (add_left_injective z)]
  · have h' : ¬ ((· + z) '' C).Finite := fun hc =>
      h (hc.of_finite_image (add_left_injective z).injOn)
    simp only [finLift, h, h', ↓reduceDIte]

-- The common root weight left after cancellation of the root cardinality.
private noncomputable def mass (L : ℕ) (β : ℝ≥0) (X : Block → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A : Block, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
    (ENNReal.ofReal |centredD2 L β A| * X A)

private noncomputable def exterior (L : ℕ) (β : ℝ≥0)
    (F : Block → Set Site → ℝ≥0∞) (A : Block) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' C : clustersOff A ω, F A C ∂percolationMeasure L β

-- In this formula Ψ may be the transpose of Φ by the public pair transport theorem.
private theorem scaled_rows (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ Ψ : Set Site → Set Site → ℝ≥0∞)
    (hs : (∫⁻ ω, Auxiliary276.Rrow L Φ ω ∂percolationMeasure L β) =
      ∫⁻ ω, Auxiliary276.Rrow L Ψ ω ∂percolationMeasure L β)
    (hz : ∀ A C, ¬C.Finite → Ψ A C = 0)
    (F : Block → Set Site → ℝ≥0∞)
    (hp : ∀ A C : Block, C.Nonempty →
      ENNReal.ofReal (flowG L β * (volumeSecondMoment L β).toReal) *
        ((C.card : ℝ≥0∞) * mergeRate L A C * Ψ A C) =
      ENNReal.ofReal |centredD2 L β A| * F A C) :
    ENNReal.ofReal (flowG L β * (volumeSecondMoment L β).toReal) *
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * Φ A C) =
      mass L β (exterior L β F) := by
  classical
  let row (f : Set Site → Set Site → ℝ≥0∞) (C A : Set Site) :=
    (C.encard : ℝ≥0∞) * mergeRate L A C * f A C
  simp_rw [Auxiliary276.Rrow_eq_tsum,
    fun ω => Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
      (fun C => mergeRate L (cluster ω 0) C * Φ (cluster ω 0) C),
    fun ω => Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
      (fun C => mergeRate L (cluster ω 0) C * Ψ (cluster ω 0) C),
    ← mul_assoc] at hs
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ Φ, hs,
    Auxiliary227.lintegral_pairs_eq_tsum hβ (row Ψ) (fun C A hc => by simp [row, hz A C hc]),
    ← ENNReal.tsum_mul_left, mass]
  refine tsum_congr fun A => ?_
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    exterior, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  have hn : C.val.Nonempty := by
    obtain ⟨x, _, hx⟩ := C.property
    exact ⟨x, hx ▸ mem_cluster_self _ _⟩
  obtain ⟨B, hB⟩ := (Auxiliary214.finite_of_mem_clustersOff hω C).exists_finset_coe
  rw [← hB] at hn ⊢
  simpa only [row, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
    hp A B (Finset.coe_nonempty.mp hn)

-- Collect the real factors before cancelling the positive denominator. The loss
-- and the merge rate can be arbitrary extended nonnegative reals.
private theorem scale_weight {k t d a n : ℝ} {c : ℕ} (w x : ℝ≥0∞)
    (hk : 0 < k) (ht : 0 ≤ t) (hd : 0 < d) (he : k * c * t = d * a) :
    ENNReal.ofReal k * ((c : ℝ≥0∞) * w *
      (ENNReal.ofReal (t * n) * (x / ENNReal.ofReal d))) =
    ENNReal.ofReal n * (w * (ENNReal.ofReal a * x)) := by
  have eq : ENNReal.ofReal k * (c : ℝ≥0∞) * ENNReal.ofReal t =
      ENNReal.ofReal d * ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hk.le,
      ← ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_mul hd.le]
  rw [ENNReal.ofReal_mul ht]
  calc
    _ = (ENNReal.ofReal k * (c : ℝ≥0∞) * ENNReal.ofReal t) *
        (x / ENNReal.ofReal d) * (ENNReal.ofReal n * w) := by ac_rfl
    _ = _ := by
      rw [eq, mul_comm (ENNReal.ofReal d), mul_assoc (ENNReal.ofReal a),
        ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top]
      ac_rfl

private theorem norm_toReal_le (x : ℝ≥0∞) : ‖x.toReal‖ₑ ≤ x := by
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private theorem norm_term (w x y z : ℝ≥0∞) (c : ℕ) :
    ‖w.toReal * (x.toReal + 2 * y.toReal + 2 * (c : ℝ) * z.toReal)‖ₑ ≤
    w * x + 2 * (w * y) + 2 * (w * (c * z)) := by
  have h2 : ‖(2 : ℝ)‖ₑ = 2 := by rw [Real.eNorm_eq_ofReal_abs]; norm_num
  have hc : ‖(c : ℝ)‖ₑ = c := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_natCast]
  rw [eNorm_mul]
  calc
    _ ≤ w * (x + 2 * y + 2 * c * z) := by
      refine mul_le_mul' (norm_toReal_le _) ((eNorm_add_le _ _).trans (add_le_add
        ((eNorm_add_le _ _).trans (add_le_add (norm_toReal_le _) ?_)) ?_))
      · rw [eNorm_mul, h2]
        exact mul_le_mul' le_rfl (norm_toReal_le y)
      · rw [eNorm_mul, eNorm_mul, h2, hc]
        exact mul_le_mul' le_rfl (norm_toReal_le z)
    _ = _ := by ring

private theorem row_bound (L : ℕ) (β : ℝ≥0) (D : ℕ → Block → Block → ℝ≥0∞) (A : Block) :
    ‖∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal *
      finLift (fun B => (D 2 A B).toReal + 2 * (D 2 B A).toReal +
        2 * (B.card : ℝ) * (D 1 B A).toReal) C ∂percolationMeasure L β‖ₑ ≤
    exterior L β (fun a C => mergeRate L a C * finLift (D 2 a) C) A +
    2 * exterior L β (fun a C => mergeRate L a C * finLift (fun b => D 2 b a) C) A +
    2 * exterior L β (fun a C => mergeRate L a C *
      finLift (fun b => (b.card : ℝ≥0∞) * D 1 b a) C) A := by
  let S (f : Block → ℝ≥0∞) (ω : Bond → Bool) :=
    ∑' C : clustersOff A ω, mergeRate L A C * finLift f C
  have hm (f : Block → ℝ≥0∞) : Measurable (S f) :=
    Auxiliary45.measurable_tsum_clustersOff A (fun C => mergeRate L A C * finLift f C)
      (fun C hc => by simp [finLift, hc])
  have hm2 (f : Block → ℝ≥0∞) : Measurable (fun ω => 2 * S f ω) := (hm f).const_mul _
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  unfold exterior
  rw [← lintegral_const_mul' 2 _ (by simp), ← lintegral_const_mul' 2 _ (by simp),
    ← lintegral_add_left (hm (D 2 A)),
    ← lintegral_add_right _ (hm2 (fun b => (b.card : ℝ≥0∞) * D 1 b A))]
  apply lintegral_mono
  intro ω
  dsimp only [S]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun C => ?_)
  by_cases hc : C.val.Finite
  · obtain ⟨B, hB⟩ := hc.exists_finset_coe
    rw [← hB]
    simp only [finLift_coe]
    exact norm_term _ _ _ _ _
  · simp [finLift, hc]

private theorem average_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (e H : Block → ℝ) (X Y Z : Block → ℝ≥0∞)
    (he : ∀ A, e A = flowG L β * (volumeSecondMoment L β).toReal * A.card * centredD2 L β A)
    (hH : ∀ A, ‖H A‖ₑ ≤ X A + 2 * Y A + 2 * Z A) :
    ENNReal.ofReal (-2 * clusterAverageReal L β (finLift fun A => e A * H A)) ≤
      ENNReal.ofReal (flowG L β * (volumeSecondMoment L β).toReal) *
        (2 * mass L β X + 4 * mass L β Y + 4 * mass L β Z) := by
  let k := flowG L β * (volumeSecondMoment L β).toReal
  have hk : 0 < k := scale_pos hL hβ
  have hnorm (x : ℝ) : ENNReal.ofReal (-2 * x) ≤ 2 * ‖x‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs x])
  unfold clusterAverageReal
  refine (hnorm _).trans ((mul_le_mul' le_rfl (eNorm_integral_le_lintegral_eNorm _)).trans ?_)
  rw [lintegral_comp_cluster_eq_tsum hβ (fun C =>
    ‖finLift (fun A => e A * H A) C / (C.encard : ℝ≥0∞).toReal‖ₑ)]
  unfold mass
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, he]
  by_cases ha : A.card = 0
  · simp [ha]
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha
  have ht : k * A.card * centredD2 L β A * H A / (A.card : ℝ) =
      k * centredD2 L β A * H A := by field_simp
  rw [ht, eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs k, abs_of_pos hk,
    Real.eNorm_eq_ofReal_abs (centredD2 L β A)]
  apply le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hH A))))
  dsimp only [k]
  exact le_of_eq (by ring)

private theorem normalize {g m χ : ℝ} (hg : 0 < g) (hχ : 0 < χ) (hk : 0 < g * m)
    {x y z p q r : ℝ≥0∞}
    (hp : ENNReal.ofReal (g * m) * p = x)
    (hq : ENNReal.ofReal (g * m) * q = y)
    (hr : ENNReal.ofReal (g * m) * r = z) :
    ENNReal.ofReal (g * m) * (2 * x + 4 * y + 4 * z) =
      ENNReal.ofReal (g ^ 3 * m ^ 2 * χ ^ 2) *
        (2 * (p / ENNReal.ofReal (g * χ ^ 2)) +
         4 * (q / ENNReal.ofReal (g * χ ^ 2)) +
         4 * (r / ENNReal.ofReal (g * χ ^ 2))) := by
  let d := ENNReal.ofReal (g * χ ^ 2)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < g * χ ^ 2)).ne'
  have h (u : ℝ≥0∞) : d * (u / d) = u :=
    ENNReal.mul_div_cancel hd ENNReal.ofReal_ne_top
  have he : ENNReal.ofReal (g ^ 3 * m ^ 2 * χ ^ 2) =
      ENNReal.ofReal (g * m) * (ENNReal.ofReal (g * m) * d) := by
    rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le]
    congr 1
    ring
  rw [← hp, ← hq, ← hr, he, mul_assoc _ (_ * d), mul_assoc _ d, mul_add d, mul_add d,
    mul_left_comm d 2, mul_left_comm d 4, mul_left_comm d 4, h, h, h]
  ring

end Auxiliary913

open Auxiliary913

set_option linter.unusedVariables false in
/-- The same-end identity is used at the second moment. -/
theorem second_attachment_H_term_bound_of_inputs
    (h_exterior_same_end_deletion_identity : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := fun C : Finset (Fin 6 → ℤ) => ∑' x,
        ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let right := ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 *
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β
      right < ⊤ ∧
      (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift ℓ C ∂percolationMeasure L β) =
        right)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let T := fun (A : Finset Site) (f : Finset Site → ℝ) =>
      ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β
    let H₂ := fun A => T A (fun C => ℓ 2 A C + 2 * ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Z := normalizedVolume L β
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ' := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ' m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    ENNReal.ofReal (-2 * clusterAverageReal L β (finLift fun A => e β 2 A * H₂ A)) ≤
      ENNReal.ofReal (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2) *
        (2 * near + 4 * far + 4 * far₁) := by
  intro Site a S c e ℓ T H₂ n₁ n₂ Z E ℓ' loss near far far₁
  let X := exterior L β (fun A C => mergeRate L A C * finLift (ℓ' 2 A) C)
  let Y := exterior L β (fun A C => mergeRate L A C * finLift (fun B => ℓ' 2 B A) C)
  let U := exterior L β (fun A C => mergeRate L A C *
    finLift (fun B => (B.card : ℝ≥0∞) * ℓ' 1 B A) C)
  refine (average_bound hL hβ (e β 2) H₂ X Y U (centred_score hL hβ)
    (row_bound L β ℓ')).trans (le_of_eq ?_)
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hg := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hb)
  have hk := scale_pos hL hβ
  have hZ (C : Block) : Z C = (C.card : ℝ) / zetaReal L β := by
    rw [show Z = normalizedVolume L β from rfl, normalizedVolume,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  have hz (m : ℕ) (A C : Set Site) (h : ¬ A.Finite ∨ ¬ C.Finite) : loss m A C = 0 :=
    Auxiliary276.finLift2_zero (fun a b => ℓ' m a b /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * a.card)) A C h
  have hi (m : ℕ) (z : Site) (A C : Set Site) :
      loss m ((· + z) '' A) ((· + z) '' C) = loss m A C :=
    Auxiliary276.finLift2_image (fun a b => ℓ' m a b /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * a.card))
      (fun a b z => Auxiliary276.loss_image_finset L β m _ a b z) z A C
  have hn (z : Site) (A : Set Site) : n₂ ((· + z) '' A) = n₂ A :=
    centred_image L β z A
  dsimp only [near, far, far₁, E]
  refine Auxiliary913.normalize hg hχ hk ?_ ?_ ?_
  · -- The same-end identity replaces the first loss by a squared rate and volume.
    let V (A : Block) (C : Set Site) := mergeRate L A C ^ 2 * (C.encard : ℝ≥0∞) ^ 2
    have hx : X = exterior L β V := funext fun A =>
      (h_exterior_same_end_deletion_identity L β hβ A 2 (by decide)).2
    rw [hx]
    let f (A C : Set Site) := ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β))
    refine scaled_rows hβ f f rfl ?_ V ?_
    · intro A C hc
      simp [f, Z, normalizedVolume, Set.encard_eq_top hc]
    intro A C _
    dsimp only [V, f, n₂]
    rw [hZ, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    have h := scale_weight (c := C.card) (t := (C.card : ℝ) / zetaReal L β)
      (a := (C.card : ℝ) ^ 2) (n := |centredD2 L β A|) (mergeRate L A C)
      (mergeRate L A C) hk (by positivity) (mul_pos hg hχ) (by
        rw [volumeSecondMoment_toReal_eq hβ]
        field_simp)
    rw [h, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    ring
  · -- Exchange the endpoints in the second-moment loss.
    let f (A C : Set Site) := ENNReal.ofReal |n₂ C| * loss 2 A C
    have hs := Auxiliary276.lintegral_Rrow_swap L β f
      (fun z A C => by dsimp only [f]; rw [hn, hi])
      (fun A C h => by simp only [f, hz 2 A C h, mul_zero])
    refine scaled_rows hβ f _ hs (fun A C hc => by simp [f, hz 2 C A (.inl hc)]) _ ?_
    intro A C hc
    have hpos : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
    dsimp only [f, n₂, loss]
    rw [finLift_coe, finLift_coe, finLift_coe, finLift_coe, volumeMoment_two]
    simpa only [one_mul, ENNReal.ofReal_one] using
      scale_weight (c := C.card) (t := 1) (a := 1) (n := |centredD2 L β A|)
        (mergeRate L A C) (ℓ' 2 C A) hk zero_le_one (mul_pos hk hpos) (by ring)
  · -- The first-moment loss has an additional normalized volume.
    let f (A C : Set Site) := ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C
    have hs := Auxiliary276.lintegral_Rrow_swap L β f
      (fun z A C => by
        dsimp only [f, Z, normalizedVolume]
        rw [hn, hi, (add_left_injective z).encard_image])
      (fun A C h => by simp only [f, hz 1 A C h, mul_zero])
    refine scaled_rows hβ f _ hs (fun A C hc => by simp [f, hz 1 C A (.inl hc)]) _ ?_
    intro A C hc
    have hpos : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
    dsimp only [f, n₂, loss]
    rw [hZ, finLift_coe, finLift_coe, finLift_coe, finLift_coe, volumeMoment_one,
      ← chiReal_coe]
    simpa only [ENNReal.ofReal_natCast] using
      scale_weight (c := C.card) (t := (C.card : ℝ) / zetaReal L β) (a := (C.card : ℝ))
        (n := |centredD2 L β A|) (mergeRate L A C) (ℓ' 1 C A) hk (by positivity)
        (mul_pos (mul_pos hg hχ) hpos) (by
          rw [volumeSecondMoment_toReal_eq hβ]
          field_simp)

end Z6
