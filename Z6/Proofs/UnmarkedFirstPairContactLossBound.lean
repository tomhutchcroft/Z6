module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Unmarked first pair contact loss bound

Cauchy-Schwarz is proved as a Young inequality for the pair bracket, optimised over the Young
parameter.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

set_option linter.unusedVariables false

namespace Z6
namespace Auxiliary280

noncomputable def pairBr (L : ℕ) (β : ℝ≥0)
    (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * Φ A C)

noncomputable def rowB (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) * Φ (cluster ω 0) B.1

theorem pairBr_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairBr L β Φ = ∫⁻ ω, rowB L Φ ω ∂percolationMeasure L β :=
  (Auxiliary45.lintegral_pair_row_eq_rootBracket hβ Φ).symm

theorem rowB_eq_tsum (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) :
    rowB L Φ ω = ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) := by
  rw [Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun B => mergeRate L (cluster ω 0) B * Φ (cluster ω 0) B)]
  unfold rowB
  exact tsum_congr fun B => mul_assoc _ _ _

theorem measurable_rowB (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hΦ0 : ∀ A C, ¬A.Finite ∨ ¬C.Finite → Φ A C = 0) : Measurable (rowB L Φ) := by
  have : rowB L Φ = fun ω => ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) :=
    funext (rowB_eq_tsum L Φ)
  rw [this]
  refine Measurable.tsum fun y => ?_
  have := Auxiliary45.measurable_pair_of_zero_infinite
    (fun A B => if B = A then 0 else mergeRate L A B * Φ A B)
    (fun A B hA => by simp [hΦ0 A B (Or.inl hA)])
    (fun A B hB => by simp [hΦ0 A B (Or.inr hB)]) 0 y
  exact this

/-- The deletion loss numerator is at most the attachment moment (the support of the weight on `x ∈ A`
is killed by the deleted-root convention). -/
theorem ell_le_attach {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (hm : m ≠ 0) (A C : Finset (Fin 6 → ℤ)) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)) ≤ attachMoment L β A m := by
  calc _ ≤ ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x :=
        tsum_le_tsum fun x => mul_le_mul' le_rfl tsub_le_self
    _ = ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x := by
        symm
        refine tsum_subtype_eq_of_support_subset
          (f := fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x)
          (s := {x | x ∉ A}) ?_
        intro x hx
        by_contra hxA
        apply hx
        have : x ∈ A := by simpa using hxA
        simp [offMoment_of_mem L β this hm]
    _ = _ := rfl

theorem rate_ge {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A C : Finset (Fin 6 → ℤ)) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card) ≤
    ENNReal.ofReal (attachRate L β 1 A) := by
  by_cases hA : A.card = 0
  · have hA' : A = ∅ := Finset.card_eq_zero.mp hA
    subst hA'
    simp [attachWeight]
  · have hc : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hA
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
    have hv : (volumeMoment L β 1).toReal = chiReal L β := by
      rw [volumeMoment_one]; simp [chiReal]
    have hden : 0 < flowG L β * (volumeMoment L β 1).toReal * A.card := by
      rw [hv]; positivity
    have hS : attachMoment L β A 1 ≠ ⊤ :=
      (lt_of_le_of_lt (Auxiliary49.attachMoment_le hL β A 1)
        (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 1))).ne
    refine (ENNReal.div_le_div_right (ell_le_attach hL hβ 1 one_ne_zero A C) _).trans ?_
    unfold attachRate
    have e : flowG L β * (A.card : ℝ) * (volumeMoment L β 1).toReal =
        flowG L β * (volumeMoment L β 1).toReal * A.card := by ring
    rw [e, ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_toReal hS]

theorem loss1_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A C : Set (Fin 6 → ℤ)) :
    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
        (offMoment L β A' 1 x - offMoment L β (A' ∪ C') 1 x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A ≤
    ENNReal.ofReal (finLift (attachRate L β 1) A) := by
  refine (Auxiliary274.finLift_mono (F' := fun A' => ENNReal.ofReal (attachRate L β 1 A'))
    (fun A' => ?_) A).trans ?_
  · unfold finLift
    split_ifs with hC
    · exact rate_ge hL hβ hG A' _
    · exact bot_le
  · unfold finLift
    split_ifs
    · exact le_rfl
    · simp

/-- Young's inequality with the weight `d` (`l ≤ d`). -/
theorem pair_young (Yv l d : ℝ≥0∞) (hd : d ≠ ⊤) (hl : l ≤ d) {t : ℝ} (ht : 0 < t) :
    2 * (Yv * l) ≤ ENNReal.ofReal t * (Yv ^ 2 * d) + (ENNReal.ofReal t)⁻¹ * (l ^ 2 / d) := by
  by_cases hd0 : d = 0
  · have : l = 0 := le_antisymm (hd0 ▸ hl) bot_le
    simp [this]
  · have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have h := Auxiliary276.ennreal_amgm Yv l (ENNReal.ofReal t * d) (mul_ne_zero ht0 hd0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd)
    rw [ENNReal.mul_inv (Or.inl ht0) (Or.inl ENNReal.ofReal_ne_top)] at h
    calc 2 * (Yv * l) ≤ _ := h
      _ = _ := by rw [div_eq_mul_inv]; ring

theorem young_E {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P X Y' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hX0 : ∀ A C, (¬A.Finite ∨ ¬C.Finite) → X A C = 0) {t : ℝ} (ht : 0 < t)
    (hpt : ∀ A C, 2 * P A C ≤ ENNReal.ofReal t * X A C + (ENNReal.ofReal t)⁻¹ * Y' A C) :
    2 * pairBr L β P ≤ ENNReal.ofReal t * pairBr L β X +
      (ENNReal.ofReal t)⁻¹ * pairBr L β Y' := by
  have hc : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc' : (ENNReal.ofReal t)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne'
  have hlin : ∀ (c : ℝ≥0∞) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) ω,
      rowB L (fun A C => c * Φ A C) ω = c * rowB L Φ ω := by
    intro c Φ ω
    unfold rowB
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun B => by ring
  have hrow : ∀ ω, 2 * rowB L P ω ≤
      rowB L (fun A C => ENNReal.ofReal t * X A C) ω +
        rowB L (fun A C => (ENNReal.ofReal t)⁻¹ * Y' A C) ω := by
    intro ω
    unfold rowB
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun B => ?_
    calc 2 * (((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) * P (cluster ω 0) B.1)
        = ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
          (2 * P (cluster ω 0) B.1) := by ring
      _ ≤ ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
          (ENNReal.ofReal t * X (cluster ω 0) B.1 +
            (ENNReal.ofReal t)⁻¹ * Y' (cluster ω 0) B.1) := by
          gcongr
          exact hpt _ _
      _ = _ := by ring
  have hmX : Measurable (rowB L (fun A C => ENNReal.ofReal t * X A C)) :=
    measurable_rowB L _ (fun A C h => by simp [hX0 A C h])
  calc 2 * pairBr L β P = ∫⁻ ω, 2 * rowB L P ω ∂percolationMeasure L β := by
        rw [pairBr_eq hβ, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ ∫⁻ ω, (rowB L (fun A C => ENNReal.ofReal t * X A C) ω +
          rowB L (fun A C => (ENNReal.ofReal t)⁻¹ * Y' A C) ω) ∂percolationMeasure L β :=
        lintegral_mono hrow
    _ = (∫⁻ ω, rowB L (fun A C => ENNReal.ofReal t * X A C) ω ∂percolationMeasure L β) +
        ∫⁻ ω, rowB L (fun A C => (ENNReal.ofReal t)⁻¹ * Y' A C) ω ∂percolationMeasure L β :=
        lintegral_add_left hmX _
    _ = _ := by
        simp_rw [hlin]
        rw [lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hc', pairBr_eq hβ,
          pairBr_eq hβ]

theorem real_cs (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 2 * x ≤ t * a + t⁻¹ * b) :
    x ≤ Real.sqrt a * Real.sqrt b := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · rw [← hx0]; positivity
  by_cases ha0 : a = 0
  · exfalso
    have h1 := h ((b + 1) / x) (by positivity)
    rw [ha0, inv_div] at h1
    have h2 : x / (b + 1) * b ≤ x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  by_cases hb0 : b = 0
  · exfalso
    have h1 := h (x / a) (by positivity)
    rw [hb0] at h1
    have h2 : x / a * a = x := div_mul_cancel₀ x ha0
    nlinarith
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 hapos
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hbpos
  have h1 := h (Real.sqrt b / Real.sqrt a) (by positivity)
  have key : ∀ sa sb : ℝ, 0 < sa → 0 < sb →
      sb / sa * (sa * sa) + (sb / sa)⁻¹ * (sb * sb) = 2 * (sa * sb) := by
    intro sa sb h1 h2
    field_simp
    ring
  have h3 := key _ _ hsa hsb
  rw [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb] at h3
  linarith

theorem cs_of_young (x a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : ∀ t : ℝ, 0 < t → 2 * x ≤ ENNReal.ofReal t * a + (ENNReal.ofReal t)⁻¹ * b) :
    x ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
  have hx : x ≠ ⊤ := by
    have h1 := h 1 one_pos
    simp only [ENNReal.ofReal_one, one_mul, inv_one] at h1
    have h2 : 2 * x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) h1
    intro hx
    exact h2 (by rw [hx]; simp)
  have e : ∀ c : ℝ≥0∞, c ≠ ⊤ → c ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt c.toReal) := by
    intro c hc
    rw [← ENNReal.ofReal_toReal hc, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by norm_num), ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.sqrt_eq_rpow]
  rw [e a ha, e b hb, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_toReal hx]
  apply ENNReal.ofReal_le_ofReal
  apply real_cs _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  intro t ht
  have h1 := h t ht
  have h2 : ENNReal.ofReal t * a + (ENNReal.ofReal t)⁻¹ * b ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha,
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne') hb⟩
  have h3 := ENNReal.toReal_mono h2 h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne') hb),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal ht.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le] at h3
  exact h3

theorem pairBr_mono {L : ℕ} {β : ℝ≥0} {Φ Φ' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A C, Φ A C ≤ Φ' A C) : pairBr L β Φ ≤ pairBr L β Φ' :=
  Auxiliary274.rootBracket_mono fun ω A => tsum_le_tsum fun C => by gcongr; exact h _ _

theorem finLift_attach_nonneg {L : ℕ} {β : ℝ≥0} (hG : 0 ≤ flowG L β) (m : ℕ)
    (A : Set (Fin 6 → ℤ)) : 0 ≤ finLift (attachRate L β m) A := by
  unfold finLift
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hG (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
  · exact le_rfl

theorem sq_div_le {l d : ℝ≥0∞} (h : l ≤ d) : l ^ 2 / d ≤ l := by
  by_cases hd : d = 0
  · have : l = 0 := le_antisymm (hd ▸ h) bot_le
    simp [this]
  · calc l ^ 2 / d = l * (l / d) := by rw [sq, mul_div_assoc]
      _ ≤ l * 1 := by gcongr; exact ENNReal.div_le_of_le_mul (by simpa using h)
      _ = l := mul_one l

theorem final_real (Cw lam κ : ℝ) (hCw : 0 < Cw) (hlam : 0 ≤ lam) (hκ : 0 < κ) :
    Real.sqrt (Cw * lam ^ (1 + κ)) * Real.sqrt (3 * lam) ≤
      (Real.sqrt (3 * Cw) + 1) * lam ^ (1 + κ / 2) := by
  set u := lam ^ (1 + κ / 2) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hlam _
  have h1 : lam ^ (1 + κ) * lam = u ^ 2 := by
    have e1 : lam ^ (1 + κ) * lam = lam ^ ((1 + κ) + 1) := by
      have e : lam ^ ((1 + κ) + 1) = lam ^ (1 + κ) * lam ^ (1 : ℝ) :=
        Real.rpow_add' hlam (by positivity)
      rw [Real.rpow_one] at e
      exact e.symm
    have e2 : u ^ 2 = lam ^ ((1 + κ / 2) + (1 + κ / 2)) := by
      rw [sq, hu, ← Real.rpow_add' hlam (by positivity)]
    rw [e1, e2]
    congr 1
    ring
  rw [← Real.sqrt_mul (by positivity)]
  have h2 : Cw * lam ^ (1 + κ) * (3 * lam) = 3 * Cw * u ^ 2 := by
    rw [← h1]; ring
  rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hu0]
  nlinarith [Real.sqrt_nonneg (3 * Cw)]

end Auxiliary280

theorem unmarked_first_pair_contact_loss_bound_of_inputs
    (h_weighted_triple_contact_bound : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let κ : ℝ := (1 / 250 : ℝ) / 8
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
            ENNReal.ofReal (C * lam ^ (1 + κ)))
    (h_pair_first_deletion_mean_identity : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let e := E (loss 1)
          let q := lossQ L β / (G ^ 2 * χ ^ 3)
          let rhs := (eta1 L β).toReal - (gRate L β + (lossP L β).toReal / (G ^ 2 * χ ^ 3)) / 2
          e < ⊤ ∧ lossP L β < ⊤ ∧
          Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
          e.toReal = q ∧ q = rhs ∧ rhs ≤ 3 * lam)
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let D₁ := finLift (attachRate L β 1)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let cs := (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (D₁ A))) ^ (1 / 2 : ℝ) *
            (E (fun A C => loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A))) ^ (1 / 2 : ℝ)
          E (fun A C => Y A C * loss 1 A C) ≤ cs ∧
          cs ≤ ENNReal.ofReal (C * lam ^ (1 + κ / 2)) := by
  obtain ⟨Cw, hCw, Lw, hW⟩ := h_weighted_triple_contact_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Lm, hM⟩ := h_pair_first_deletion_mean_identity δ M c₀ K K' hc₀ hc₀₁ hδ
  refine ⟨Real.sqrt (3 * Cw) + 1, by positivity, max (max Lw Lm) 1,
    fun L hL T hH β hβ hs hT => ?_⟩
  have hLw : Lw ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLm : Lm ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hG : 0 < flowG L β := Auxiliary274.flowG_pos hL1 hβ
  have hlam : 0 ≤ flowLambda L β := Auxiliary274.flowLambda_nonneg L β hχ
  have hW' := hW L hLw T hH β hβ hs hT
  have hM' := hM L hLm T hH β hβ hs hT
  dsimp only at hW' hM'
  obtain ⟨he, -, -, h1, h2, h3⟩ := hM'
  intro Site G χ lam E Y ell loss D₁ κ cs
  have hloss : ∀ A C : Set (Fin 6 → ℤ), loss 1 A C ≤ ENNReal.ofReal (D₁ A) :=
    fun A C => Auxiliary280.loss1_le hL1 hβ hG A C
  have hloss0 : ∀ A C : Set (Fin 6 → ℤ), (¬A.Finite ∨ ¬C.Finite) → loss 1 A C = 0 :=
    fun A C h => Auxiliary276.finLift2_zero (fun A' C' => ell 1 A' C' /
      ENNReal.ofReal (G * (volumeMoment L β 1).toReal * A'.card)) A C h
  have hEdef : ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
      E f = Auxiliary280.pairBr L β f / ENNReal.ofReal (G * χ ^ 2) := fun f => rfl
  -- the three brackets
  have hb : E (fun A C => loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A)) ≤ ENNReal.ofReal (3 * lam) := by
    have h4 : E (loss 1) ≤ ENNReal.ofReal (3 * lam) := by
      calc E (loss 1) = ENNReal.ofReal (E (loss 1)).toReal := (ENNReal.ofReal_toReal he.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [h1, h2]; exact h3)
    refine le_trans ?_ h4
    simp only [hEdef]
    exact ENNReal.div_le_div_right (Auxiliary280.pairBr_mono fun A C => Auxiliary280.sq_div_le (hloss A C)) _
  have ha : E (fun A C => Y A C ^ 2 * ENNReal.ofReal (D₁ A)) ≤
      ENNReal.ofReal (Cw * lam ^ (1 + κ)) := by
    have hX : E (fun A C => Y A C ^ 2 * ENNReal.ofReal (D₁ A)) ≤
        E (fun A C => Y A C ^ 2 * ENNReal.ofReal
          ((1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A) ^ 2)) := by
      simp only [hEdef]
      refine ENNReal.div_le_div_right (Auxiliary280.pairBr_mono fun A C => ?_) _
      gcongr
      have h5 := Auxiliary280.finLift_attach_nonneg hG.le 1 A
      have h6 := Auxiliary280.finLift_attach_nonneg hG.le 2 A
      show finLift (attachRate L β 1) A ≤
        (1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A) ^ 2
      nlinarith
    exact hX.trans (le_self_add.trans hW')
  have ha' : E (fun A C => Y A C ^ 2 * ENNReal.ofReal (D₁ A)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hb' : E (fun A C => loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨?_, ?_⟩
  · refine Auxiliary280.cs_of_young _ _ _ ha' hb' fun t ht => ?_
    let X' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ := fun A C =>
      if C.Finite then Y A C ^ 2 * ENNReal.ofReal (D₁ A) else 0
    have hX0 : ∀ A C, (¬A.Finite ∨ ¬C.Finite) → X' A C = 0 := by
      intro A C h
      by_cases hC : C.Finite
      · have hA : ¬A.Finite := h.resolve_right (not_not.2 hC)
        have : D₁ A = 0 := by simp [D₁, finLift, hA]
        simp [X', hC, this]
      · simp [X', hC]
    have hpt : ∀ A C, 2 * (Y A C * loss 1 A C) ≤ ENNReal.ofReal t * X' A C +
        (ENNReal.ofReal t)⁻¹ * (loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A)) := by
      intro A C
      by_cases hC : C.Finite
      · simp only [X', hC, ite_true]
        exact Auxiliary280.pair_young _ _ _ ENNReal.ofReal_ne_top (hloss A C) ht
      · have : loss 1 A C = 0 := hloss0 A C (Or.inr hC)
        simp [this]
    have hy := Auxiliary280.young_E hβ _ X' (fun A C => loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A)) hX0 ht hpt
    have hy' : 2 * E (fun A C => Y A C * loss 1 A C) ≤ ENNReal.ofReal t * E X' +
        (ENNReal.ofReal t)⁻¹ * E (fun A C => loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A)) := by
      simp only [hEdef]
      calc 2 * (Auxiliary280.pairBr L β (fun A C => Y A C * loss 1 A C) / ENNReal.ofReal (G * χ ^ 2))
          = (2 * Auxiliary280.pairBr L β (fun A C => Y A C * loss 1 A C)) /
            ENNReal.ofReal (G * χ ^ 2) := (mul_div_assoc _ _ _).symm
        _ ≤ _ := ENNReal.div_le_div_right hy _
        _ = _ := by rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
    have hmono : E X' ≤ E (fun A C => Y A C ^ 2 * ENNReal.ofReal (D₁ A)) := by
      simp only [hEdef]
      refine ENNReal.div_le_div_right (Auxiliary280.pairBr_mono fun A C => ?_) _
      simp only [X']
      split_ifs
      · exact le_rfl
      · exact bot_le
    exact hy'.trans (by gcongr)
  · have hκ : (0 : ℝ) < κ := by norm_num [κ]
    calc cs = (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (D₁ A))) ^ (1 / 2 : ℝ) *
          (E (fun A C => loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A))) ^ (1 / 2 : ℝ) := rfl
      _ ≤ (ENNReal.ofReal (Cw * lam ^ (1 + κ))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (3 * lam)) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt (Cw * lam ^ (1 + κ)) * Real.sqrt (3 * lam)) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Auxiliary280.final_real Cw lam κ hCw hlam hκ)

end Z6

end
