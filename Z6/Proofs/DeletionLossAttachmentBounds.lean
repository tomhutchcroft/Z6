module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.TreeGraphBounds

/-!
# Nonnegativity and size of the contact loss

The proof takes `C = 1` and `L₀ = 1`: the loss numerator is dominated by the attachment moment,
and the two normalizations agree for `m = 1, 2`.
-/

public section

open Classical
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem Aux7_offMoment_le_volumeMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) (hx : x ∉ A) :
    offMoment L β A k x ≤ volumeMoment L β k := by
  simp only [offMoment, clusterOff_of_notMem hx, volumeMoment]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change ((cluster (closeAt A ω) x).encard : ℝ≥0∞) ^ k ≤
        ((cluster ω x).encard : ℝ≥0∞) ^ k
      gcongr
      intro y hy
      exact isUpperSet_connection x y (Auxiliary13.closeAt_le A ω) hy
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x
        (fun s => ((s.encard : ℝ≥0∞) ^ k))
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

private theorem Aux7_attachMoment_le_card_mul_volumeMoment {L : ℕ} (hL : 1 ≤ L)
    (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (k : ℕ) :
    attachMoment L β A k ≤ A.card * volumeMoment L β k := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  calc
    _ ≤ ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_le_tsum fun x => mul_le_mul_right
        (Aux7_offMoment_le_volumeMoment L β A k x x.property) _
    _ ≤ ∑' x : Fin 6 → ℤ,
        ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ A))
        (fun x => ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k)
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem Aux7_attachRate_le_inv_flowG {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (A : Finset (Fin 6 → ℤ)) :
    0 ≤ attachRate L β k A ∧ attachRate L β k A ≤ (flowG L β)⁻¹ := by
  have hG : 0 ≤ flowG L β :=
    flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  by_cases hGzero : flowG L β = 0
  · simp [attachRate, hGzero]
  have hGpos : 0 < flowG L β := lt_of_le_of_ne hG (Ne.symm hGzero)
  have htop : (A.card : ℝ≥0∞) * volumeMoment L β k < ⊤ :=
    ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ k)
  have hnum : (attachMoment L β A k).toReal ≤
      (A.card : ℝ) * (volumeMoment L β k).toReal := by
    have h := ENNReal.toReal_mono htop.ne (Aux7_attachMoment_le_card_mul_volumeMoment hL β A k)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  by_cases hcardzero : A.card = 0
  · have hrate : attachRate L β k A = 0 := by simp [attachRate, hcardzero]
    simp [hrate, le_of_lt (inv_pos.mpr hGpos)]
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcardzero
  have hmnonneg : 0 ≤ (volumeMoment L β k).toReal := ENNReal.toReal_nonneg
  by_cases hmzero : (volumeMoment L β k).toReal = 0
  · have hrate : attachRate L β k A = 0 := by simp [attachRate, hmzero]
    simp [hrate, le_of_lt (inv_pos.mpr hGpos)]
  have hmpos : 0 < (volumeMoment L β k).toReal :=
    lt_of_le_of_ne hmnonneg (Ne.symm hmzero)
  have hden : 0 < flowG L β * (A.card : ℝ) * (volumeMoment L β k).toReal :=
    mul_pos (mul_pos hGpos hcard) hmpos
  refine ⟨?_, ?_⟩
  · unfold attachRate
    exact div_nonneg ENNReal.toReal_nonneg hden.le
  · rw [attachRate]
    apply (div_le_iff₀ hden).mpr
    calc
      (attachMoment L β A k).toReal ≤
          (A.card : ℝ) * (volumeMoment L β k).toReal := hnum
      _ = (flowG L β)⁻¹ *
          (flowG L β * (A.card : ℝ) * (volumeMoment L β k).toReal) := by
        field_simp

/-- The normalizations agree: `G χ ζ^(m-1) |A| = G |A| m_m` for `m = 1, 2`. -/
private theorem Aux7_denominator_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (A : Finset (Fin 6 → ℤ)) :
    flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card =
      flowG L β * A.card * (volumeMoment L β m).toReal := by
  rcases hm with rfl | rfl
  · simp only [Nat.sub_self, pow_zero, mul_one, volumeMoment_one, ← chiReal_coe]
    ring
  · rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
    simp only [Nat.add_one_sub_one, pow_one]
    ring

/-- The loss numerator is at most the attachment moment. -/
private theorem Aux7_num_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m)
    (hnum : (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ B) m x)).toReal =
      contactLossNum L β m A B) :
    contactLossNum L β m A B ≤ (attachMoment L β A m).toReal := by
  have hle : (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ B) m x)) ≤ attachMoment L β A m := by
    calc _ ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x :=
          tsum_le_tsum fun x => mul_le_mul_right tsub_le_self _
      _ = attachMoment L β A m := by
          unfold attachMoment
          symm
          refine tsum_subtype_eq_of_support_subset (s := {x | x ∉ A})
            (f := fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x) ?_
          intro x hx
          by_contra hxA
          have hxA : x ∈ A := by simpa using hxA
          exact hx (by simp [offMoment_of_mem L β hxA (Nat.one_le_iff_ne_zero.mp hm)])
  have htop : (A.card : ℝ≥0∞) * volumeMoment L β m < ⊤ :=
    ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ m)
  have hne : attachMoment L β A m ≠ ⊤ :=
    ((Aux7_attachMoment_le_card_mul_volumeMoment hL β A m).trans_lt htop).ne
  rw [← hnum]
  exact ENNReal.toReal_mono hne hle

set_option linter.unusedVariables false in
/-- The two normalizations agree for m = 1, 2. -/
theorem deletion_loss_attachment_bounds_of_inputs
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (m : ℕ) (hm : m = 1 ∨ m = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
          0 ≤ contactLossNum L β m A B ∧ 0 ≤ contactLoss L β m A B ∧
          contactLoss L β m A B ≤ C * attachRate L β m A ∧
          C * attachRate L β m A ≤ C / G := by
  refine ⟨1, one_pos, 1, fun L hL T _ β hβ _ _ => ?_⟩
  intro G A B hA hAB
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have h := h_exterior_deletion_loss_nonneg L hL β hβ A B hAB m hm1
  dsimp only at h
  obtain ⟨_, _, _, hℓeq, hℓnn, -⟩ := h
  have hnum : (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ B) m x)).toReal =
      contactLossNum L β m A B := hℓeq
  have hnn : 0 ≤ contactLossNum L β m A B := hnum ▸ hℓnn
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hG : 0 ≤ flowG L β := flowG_nonneg hβ'
  have hχ := chiReal_pos hβ'
  have hζ : 0 ≤ zetaReal L β := (zero_lt_one.trans_le (one_le_zetaReal hβ')).le
  have hD := Aux7_denominator_eq hβ m hm A
  have hDnn : 0 ≤ flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card := by positivity
  have hle := Aux7_num_le hL hβ A B m hm1 hnum
  have hrate := Aux7_attachRate_le_inv_flowG hL hβ m A
  refine ⟨hnn, ?_, ?_, ?_⟩
  · exact div_nonneg hnn hDnn
  · rw [one_mul, attachRate, contactLoss, hD]
    rw [hD] at hDnn
    exact div_le_div_of_nonneg_right hle hDnn
  · rw [one_mul, one_div]
    exact hrate.2

end Z6
