module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Squared merger loss for the Fourier mark variance -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

namespace Auxiliary907

private abbrev Site := Fin 6 → ℤ

private theorem bracket_mono {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F H : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ A C : Finset Site, A.Nonempty → C.Nonempty → Disjoint A C →
      F A C ≤ H A C) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, F A C) ≤
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, H A C) := by
  unfold rootBracket
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  apply ENNReal.div_le_div_right
  refine tsum_le_tsum fun C => ?_
  obtain ⟨x, hx⟩ := C.property.1
  have hx' : x ∉ cluster ω 0 := fun hmem => C.property.2 (hx.symm.trans (cluster_eq_of_mem hmem))
  obtain ⟨A, hA⟩ := (hfin 0).exists_finset_coe
  obtain ⟨B, hB⟩ := (hfin x).exists_finset_coe
  have hC : (B : Set Site) = C.val := hB.trans hx
  have hA0 : A.Nonempty := by
    refine ⟨0, ?_⟩
    change 0 ∈ (A : Set Site)
    rw [hA]
    exact mem_cluster_self ω 0
  have hB0 : B.Nonempty := by
    refine ⟨x, ?_⟩
    change x ∈ (B : Set Site)
    rw [hB]
    exact mem_cluster_self ω x
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun y hyA hyB => ?_
    exact Auxiliary45.cluster_disjoint_of_root_cluster_eq ω A hA.symm
      (fun hmem => hx' (hA ▸ hmem)) (hB ▸ hyB) hyA
  simpa only [hA, hC] using h A B hA0 hB0 hd

private theorem bracket_congr {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F H : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ A C : Finset Site, A.Nonempty → C.Nonempty → Disjoint A C →
      F A C = H A C) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, F A C) =
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, H A C) :=
  le_antisymm (bracket_mono hβ fun A C ha hc hd => (h A C ha hc hd).le)
    (bracket_mono hβ fun A C ha hc hd => (h A C ha hc hd).ge)

private theorem bracket_scale (L : ℕ) (β : ℝ≥0) (d : ℝ≥0∞) (hd : d ≠ ⊤)
    (F : Set Site → Set Site → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, d * F A C) =
    d * rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, F A C) := by
  unfold rootBracket
  simp_rw [ENNReal.tsum_mul_left, mul_div_assoc]
  exact lintegral_const_mul' _ _ hd

private theorem unweight_pair {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → Set Site → ℝ≥0∞) :
    Auxiliary276.Ebr L β (fun A C => F A C / ((A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞))) =
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C * F A C) := by
  let Φ : Set Site → Set Site → ℝ≥0∞ :=
    fun A C => F A C / ((A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞))
  change Auxiliary276.Ebr L β Φ = _
  rw [Auxiliary276.Ebr_eq hβ]
  have hrow (ω : Bond → Bool) :
      Auxiliary276.Rrow L Φ ω =
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ cluster ω 0},
          ((C.val.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) C) * Φ (cluster ω 0) C := by
    rw [Auxiliary276.Rrow_eq_tsum, Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
      (fun C => mergeRate L (cluster ω 0) C * Φ (cluster ω 0) C)]
    exact tsum_congr fun C => (mul_assoc _ _ _).symm
  simp_rw [hrow]
  rw [Auxiliary45.lintegral_pair_row_eq_rootBracket hβ Φ]
  apply bracket_congr hβ (F := fun A C =>
    (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * Φ A C)
    (H := fun A C => mergeRate L A C * F A C)
  intro A C hA hC _
  obtain ⟨ha0, hat⟩ := Auxiliary276.encard_ne_of_finite_nonempty A.finite_toSet hA
  obtain ⟨hc0, hct⟩ := Auxiliary276.encard_ne_of_finite_nonempty C.finite_toSet hC
  let p : ℝ≥0∞ := ((A : Set Site).encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞)
  have hp : p * p⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (mul_ne_zero ha0 hc0) (ENNReal.mul_ne_top hat hct)
  change p * mergeRate L A C * (F A C / p) = mergeRate L A C * F A C
  calc
    _ = (p * p⁻¹) * (mergeRate L A C * F A C) := by rw [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [hp, one_mul]

private theorem square_norm_add_le (z w : ℂ) {a b : ℝ≥0∞}
    (ha : ‖z‖ ≤ a.toReal) (hb : ‖w‖ ≤ b.toReal) (hat : a ≠ ⊤) (hbt : b ≠ ⊤) :
    (‖z + w‖₊ : ℝ≥0∞) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have hsum := (norm_add_le z w).trans (add_le_add ha hb)
  have hs : ‖z + w‖ ^ 2 ≤ 2 * a.toReal ^ 2 + 2 * b.toReal ^ 2 := by
    calc
      _ ≤ (a.toReal + b.toReal) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ ≤ _ := by nlinarith [sq_nonneg (a.toReal - b.toReal)]
  have h := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm (z + w), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hat, ENNReal.ofReal_toReal hbt] at h
  simpa using h

private theorem normalize_pair_square (a c d w x : ℝ≥0∞)
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    (a * c * w) * (a / c * (x / (d * a)) ^ 2) = (d⁻¹) ^ 2 * (w * x ^ 2) := by
  simp only [div_eq_mul_inv,
    ENNReal.mul_inv (a := d) (b := a) (Or.inr hat) (Or.inr ha0), mul_pow]
  calc
    _ = (a * a⁻¹) ^ 2 * (c * c⁻¹) * ((d⁻¹) ^ 2 * (w * x ^ 2)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel ha0 hat, ENNReal.mul_inv_cancel hc0 hct]; simp

end Auxiliary907

open Auxiliary907

set_option linter.unusedVariables false in
/-- The squared merger loss `𝒴` is bounded by the square pair term of eq:A-evolution: square
inequality `|z+w|² ≤ 2|z|² + 2|w|²`, pair symmetry, `‖ℓ_A(C)‖ ≤ ℓ₁(A,C)`. So `Y/2 ≤ 2 G³χ⁴ sq`. -/
theorem mark_variance_Y_term_bound_of_inputs
    (h_fourier_attachment_fixed_set_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let Site := Fin 6 → ℤ
      let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
      let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
        ∑' x : Site, (attachWeight L A x : ℂ) *
          ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
      let s := fun b A => attach b A A
      let ℓ := fun A C => s β A - attach β A (A ∪ C)
      let T := fun A (f : Finset Site → ℂ) ω =>
        ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C
      let α := (clusterAverageReal L β (finLift fun A => ‖F A‖ ^ 2) : ℂ)⁻¹ *
        rootBracketComplex L β (fun _ A => conj (finLift F A) * finLift (s β) A)
      let n := fun A => s β A - α * F A
      let μ := percolationMeasure L β
      let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
      Integrable (fun ω => finLift (fun A => ‖F A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
      Integrable (fun ω => (conj (finLift F (cluster ω 0)) * finLift (s β) (cluster ω 0)) /
        (a (cluster ω 0) : ℂ)) μ ∧
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → ∀ A U,
        (∀ x : Site, Summable (fun z : Site => ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
        Summable (fun x : Site => (attachWeight L A x : ℂ) *
          ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
      (∀ A C, Disjoint A C →
        n (A ∪ C) = n A + n C - ℓ A C - ℓ C A ∧
        ‖ℓ A C‖ ≤ (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)).toReal) ∧
      ∀ A,
        (∀ᵐ ω ∂percolationMeasure L β,
          ∀ f ∈ ({s β, fun C => ℓ C A} : Set (Finset Site → ℂ)),
            Summable (fun C : clustersOff A ω => ((mergeRate L A C).toReal : ℂ) * finLift f C)) ∧
        Integrable (T A (s β)) (percolationMeasure L β) ∧
        Integrable (T A (fun C => ℓ C A)) (percolationMeasure L β) ∧
        HasDerivWithinAt (fun b : ℝ => s b.toNNReal A)
          ((∫ ω, T A (s β) ω ∂percolationMeasure L β) -
            ∫ ω, T A (fun C => ℓ C A) ω ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let ℓ := fun A C => s β A - attach β A (A ∪ C)
    let Y := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ₁ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ₁ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    Y ≤ ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) * (4 * sq) := by
  classical
  intro Site attach s ℓ Y E ℓ₁ loss sq
  have hℓ (A C : Finset Site) (hAC : Disjoint A C) : ‖ℓ A C‖ ≤ (ℓ₁ A C).toReal :=
    ((h_fourier_attachment_fixed_set_derivative L hL β hβ θ).2.2.2.1 A C hAC).2
  have hfin (A C : Finset Site) (hAC : Disjoint A C) : ℓ₁ A C ≠ ⊤ :=
    (exterior_deletion_loss_nonneg hL hβ A C hAC 1 le_rfl).2.1.ne
  let F : Set Site → Set Site → ℝ≥0∞ :=
    fun A C => finLift (fun A' => finLift (fun C' => ℓ₁ A' C' ^ 2) C) A
  let B : (Set Site → Set Site → ℝ≥0∞) → ℝ≥0∞ := fun H =>
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, H A C)
  let S : Set Site → Set Site → ℝ≥0∞ := fun A C => mergeRate L A C * F A C
  let S' : Set Site → Set Site → ℝ≥0∞ := fun A C => mergeRate L A C * F C A
  -- Pair symmetry applies to the squared unmarked loss divided by the symmetric volume weight.
  let Φ : Set Site → Set Site → ℝ≥0∞ :=
    fun A C => F A C / ((A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞))
  have hΦ (z : Site) (A C : Set Site) :
      Φ ((· + z) '' A) ((· + z) '' C) = Φ A C := by
    have hF := Auxiliary276.finLift2_image (fun A C : Finset Site => ℓ₁ A C ^ 2)
      (fun A C z => congrArg (fun x : ℝ≥0∞ => x ^ 2) (Auxiliary276.ell_image L β 1 A C z)) z A C
    simp only [Φ, (add_left_injective z).injOn.encard_image]
    rw [show F ((· + z) '' A) ((· + z) '' C) = F A C from hF]
  have hΦ0 (A C : Set Site) (h : ¬A.Finite ∨ ¬C.Finite) : Φ A C = 0 := by
    have hF : F A C = 0 := Auxiliary276.finLift2_zero _ A C h
    simp [Φ, hF]
  have hsym : B S = B S' := by
    have hswap : Auxiliary276.Ebr L β Φ = Auxiliary276.Ebr L β (fun A C => Φ C A) := by
      rw [Auxiliary276.Ebr_eq hβ, Auxiliary276.Ebr_eq hβ]
      exact Auxiliary276.lintegral_Rrow_swap L β Φ hΦ hΦ0
    have hreorder :
        (fun A C => Φ C A) =
          (fun A C : Set Site => F C A / ((A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞))) := by
      funext A C
      simp only [Φ, mul_comm]
    rw [hreorder, unweight_pair hβ (fun A C => F C A)] at hswap
    exact (unweight_pair hβ F).symm.trans hswap
  have hY : Y ≤ 4 * B S := by
    calc
      Y ≤ B (fun A C => 2 * S A C + 2 * S' A C) := by
        apply bracket_mono hβ
          (F := fun A C => mergeRate L A C *
            finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
          (H := fun A C => 2 * S A C + 2 * S' A C)
        intro A C _ _ hAC
        simp only [S, S', F, finLift_coe]
        calc
          _ ≤ mergeRate L A C * (2 * ℓ₁ A C ^ 2 + 2 * ℓ₁ C A ^ 2) :=
            mul_le_mul_right (square_norm_add_le _ _ (hℓ A C hAC) (hℓ C A hAC.symm)
              (hfin A C hAC) (hfin C A hAC.symm)) _
          _ = _ := by ring
      _ = 4 * B S := by
        calc
          _ = B (fun A C => 2 * S A C) + B (fun A C => 2 * S' A C) :=
            Auxiliary45.rootBracket_pair_add hβ (fun A C => 2 * S A C) (fun A C => 2 * S' A C)
          _ = _ := by
            have hS : B (fun A C => 2 * S A C) = 2 * B S :=
              bracket_scale L β 2 ENNReal.ofNat_ne_top S
            have hS' : B (fun A C => 2 * S' A C) = 2 * B S' :=
              bracket_scale L β 2 ENNReal.ofNat_ne_top S'
            rw [hS, hS', ← hsym]
            ring
  -- Cancel the two volume weights and then the intensity-dependent normalizers.
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  let d := ENNReal.ofReal (flowG L β * chiReal L β)
  let e := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  have het : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdInv : d⁻¹ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (by simpa using hd0)
  have hvol : (volumeMoment L β 1).toReal = chiReal L β := by
    rw [volumeMoment_one, chiReal, Real.toNNReal_coe]
  let M : Set Site → Set Site → ℝ≥0∞ := fun A C =>
    (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C *
      (((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
  have hM : B M = d⁻¹ ^ 2 * B S := by
    calc
      _ = B (fun A C => d⁻¹ ^ 2 * S A C) := by
        apply bracket_congr hβ (F := M) (H := fun A C => d⁻¹ ^ 2 * S A C)
        intro A C hA hC _
        obtain ⟨ha0, hat⟩ := Auxiliary276.encard_ne_of_finite_nonempty A.finite_toSet hA
        obtain ⟨hc0, hct⟩ := Auxiliary276.encard_ne_of_finite_nonempty C.finite_toSet hC
        have hn : ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card) =
            d * ((A : Set Site).encard : ℝ≥0∞) := by
          rw [hvol, ENNReal.ofReal_mul (mul_pos hG hχ).le]
          simp [d]
        simp only [M, S, F, loss, finLift_coe, hn]
        exact normalize_pair_square _ _ d _ _ ha0 hat hc0 hct
      _ = _ := bracket_scale L β _ hdInv S
  have hscale : ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) = d ^ 2 * e := by
    dsimp only [d, e]
    rw [← ENNReal.ofReal_pow (mul_pos hG hχ).le,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hcancel : d ^ 2 * d⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel hd0 hdt, one_pow]
  change Y ≤ ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) * (4 * (B M / e))
  rw [hscale, hM, div_eq_mul_inv]
  calc
    _ ≤ 4 * B S := hY
    _ = (d ^ 2 * d⁻¹ ^ 2) * (e * e⁻¹) * (4 * B S) := by
      rw [hcancel, ENNReal.mul_inv_cancel he0 het, one_mul, one_mul]
    _ = _ := by ac_rfl

end Z6
