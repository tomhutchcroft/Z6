module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.Rerooting
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.UnmarkedFirstPairContactLossBound

/-!
# Weighted two-end deficit under the joining pair law

The two mean estimates and the weighted contact estimate enter Cauchy–Schwarz. The pair tail with
zero pivotal marks controls the part above the volume cutoff.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1298

open Auxiliary282

private abbrev Site := Fin 6 → ℤ
private abbrev Test := Set Site → Set Site → ℝ≥0∞

private theorem pair_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℝ≥0∞) (F H : Test) :
    pairE L β d (fun A C => F A C + H A C) = pairE L β d F + pairE L β d H := by
  unfold pairE
  rw [← ENNReal.add_div]
  congr 1
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hβ
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F A C)
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * H A C)

private theorem weighted_cs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℝ≥0∞) (Y W N : Test) (hw : ∀ A C, W A C ≠ ⊤)
    (hn : ∀ A C, Disjoint A C → A.Nonempty → C.Nonempty → N A C ≤ W A C)
    (hX : pairE L β d (fun A C => Y A C ^ 2 * W A C) ≠ ⊤)
    (hN : pairE L β d N ≠ ⊤) :
    pairE L β d (fun A C => Y A C * N A C) ≤
      (pairE L β d (fun A C => Y A C ^ 2 * W A C) * pairE L β d N) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine Auxiliary280.cs_of_young _ _ _ hX hN fun t ht => ?_
  rw [← pairE_const_mul 2 ENNReal.ofNat_ne_top,
    ← pairE_const_mul _ ENNReal.ofReal_ne_top,
    ← pairE_const_mul _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne'),
    ← pair_add hβ]
  refine pairE_mono_on fun ω C hC hne => ?_
  have hCn : C.Nonempty := by
    obtain ⟨x, rfl⟩ := hC
    exact ⟨x, mem_cluster_self ω x⟩
  have h := hn _ _ (pair_disjoint ω C hC hne) ⟨0, mem_cluster_self ω 0⟩ hCn
  exact (Auxiliary280.pair_young _ _ _ (hw _ _) h ht).trans
    (add_le_add le_rfl (mul_le_mul_right (Auxiliary280.sq_div_le h) _))

private theorem lift_le {L : ℕ} {β : ℝ≥0} (m : ℕ+) (W : Test)
    (hp : ∀ A C : Finset Site, Disjoint A C → A.Nonempty → C.Nonempty →
      clockPairDeficit L β m A C ≤ attachRate L β 1 A * attachRate L β m C)
    (hw : ∀ A C : Finset Site,
      ENNReal.ofReal (attachRate L β 1 A * attachRate L β m C) ≤ W A C)
    (A C : Set Site) (hd : Disjoint A C) (ha : A.Nonempty) (hc : C.Nonempty) :
    ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') C) A) ≤ W A C := by
  by_cases hA : A.Finite
  · by_cases hC : C.Finite
    · have hd' : Disjoint hA.toFinset hC.toFinset :=
        Finset.disjoint_coe.mp (by simpa only [hA.coe_toFinset, hC.coe_toFinset] using hd)
      have h := hp _ _ hd' (hA.toFinset_nonempty.mpr ha) (hC.toFinset_nonempty.mpr hc)
      simpa only [finLift, hA, hC, dite_true, hA.coe_toFinset, hC.coe_toFinset] using
        (ENNReal.ofReal_le_ofReal h).trans (hw _ _)
    · simp [finLift, hC]
  · simp [finLift, hA]

private theorem rate_nonneg {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (A : Finset Site) (m : ℕ) : 0 ≤ attachRate L β m A :=
  div_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hG.le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)

private theorem rate_product {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (m : ℕ+) (hm : m = 1 ∨ m = 2) (A C : Finset Site) :
    ENNReal.ofReal (attachRate L β 1 A * attachRate L β m C) ≤
      ENNReal.ofReal (finLift (attachRateSum L β) A * finLift (attachRateSum L β) C) := by
  rw [finLift_coe, finLift_coe]
  unfold attachRateSum
  apply ENNReal.ofReal_le_ofReal
  have h₁ : attachRate L β 1 A ≤ 1 + attachRate L β 1 A + attachRate L β 2 A := by
    linarith [rate_nonneg hG A 2]
  have h₂ : attachRate L β m C ≤ 1 + attachRate L β 1 C + attachRate L β 2 C := by
    rcases hm with rfl | rfl
    · change attachRate L β 1 C ≤ _
      linarith [rate_nonneg hG C 2]
    · change attachRate L β 2 C ≤ _
      linarith [rate_nonneg hG C 1]
  exact mul_le_mul h₁ h₂ (rate_nonneg hG C _) ((rate_nonneg hG A _).trans h₁)

private theorem rate_crude {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A C : Finset Site) :
    ENNReal.ofReal (attachRate L β 1 A * attachRate L β 1 C) ≤
      ENNReal.ofReal (flowG L β ^ (-(2 : ℝ))) := by
  rw [Real.rpow_neg hG.le, Real.rpow_two, ← inv_pow, sq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (Auxiliary45.attachRate_one_le_inv_flowG hL hβ hG A)
    (Auxiliary45.attachRate_one_le_inv_flowG hL hβ hG C) (rate_nonneg hG C _) (by positivity))

private theorem weight_le (L : ℕ) (β : ℝ≥0) (A C : Set Site) :
    let D := finLift (attachRateSum L β)
    let S := fun B => 1 + finLift (attachRate L β 1) B + finLift (attachRate L β 2) B
    ENNReal.ofReal (D A * D C) ≤ ENNReal.ofReal (S A * S C) := by
  by_cases ha : A.Finite
  · by_cases hc : C.Finite
    · simp [finLift, ha, hc, attachRateSum]
    · simp [finLift, hc]
  · simp [finLift, ha]

private theorem cs_exponent {a b : ℝ≥0∞} {c e l : ℝ} (κ : ℝ)
    (hc : 0 < c) (he : 0 < e) (hl : 0 < l)
    (ha : a ≤ ENNReal.ofReal (c * l ^ (1 + κ)))
    (hb : b ≤ ENNReal.ofReal (e * l ^ (1 - κ / 4))) :
    (a * b) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal
      ((c * e) ^ (1 / 2 : ℝ) * l ^ (1 + 3 * κ / 8)) := by
  refine (ENNReal.rpow_le_rpow (mul_le_mul' ha hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), mul_mul_mul_comm,
    ← Real.rpow_add hl, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hl.le, show ((1 + κ) + (1 - κ / 4)) * (1 / 2) = 1 + 3 * κ / 8 by ring]

private abbrev Marks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 0 → ℝ≥0∞)

private noncomputable def excess (t g x y : ℝ≥0∞) : ℝ≥0∞ :=
  if t < x then x * y * g else 0

/-- Use the shape law with an empty family of pivotal marks. -/
private theorem tail_transfer {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ζ gc : ℝ) (d t g u : ℝ≥0∞)
    (ht : ∀ μ : Measure Marks,
      (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
        Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
        (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pairE L β d (fun A C =>
          F ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ((C.encard : ℝ≥0∞) / ENNReal.ofReal ζ)
            (mergeRate L A C / ENNReal.ofReal gc))) →
      let X := fun p : Marks => 1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
      (∫⁻ p in {p | t < X p}, X p ^ (1 : ℝ) * p.2.2.1 ^ (1 : ℝ) * g ∂μ) ≤ u) :
    let Z := fun A : Set Site => (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
    let Y := fun A C => mergeRate L A C / ENNReal.ofReal gc
    pairE L β d (fun A C => excess t g (1 + Z A + Z C + Y A C) (Y A C)) ≤ u := by
  obtain ⟨ν, hν⟩ := exists_shape_measure hβ ζ gc d
  let φ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → Marks := fun p => (p.1, p.2.1, p.2.2, fun _ => 0)
  have hφ : Measurable φ := by unfold φ; fun_prop
  let μ := ν.map φ
  have hm : ∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
      Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
      (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pairE L β d (fun A C =>
        F ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ((C.encard : ℝ≥0∞) / ENNReal.ofReal ζ)
          (mergeRate L A C / ENNReal.ofReal gc)) := by
    intro F hF
    have hproj : Measurable fun p : Marks => (p.1, p.2.1, p.2.2.1) := by fun_prop
    exact (lintegral_map (f := fun p : Marks => F p.1 p.2.1 p.2.2.1)
      (hF.comp hproj) hφ).trans (hν _ hF)
  have hmeas : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ =>
      excess t g (1 + p.1 + p.2.1 + p.2.2) p.2.2 := by
    unfold excess
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  refine (hm (fun a b y => excess t g (1 + a + b + y) y) hmeas).symm.le.trans ?_
  have h := ht μ hm
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ENNReal.rpow_one] at h
  rw [← lintegral_indicator (measurableSet_lt measurable_const (by fun_prop))] at h
  simpa only [excess, Set.indicator_apply, Set.mem_ofPred_eq] using h

private theorem cap_point {t g z x y a b : ℝ≥0∞}
    (ht : 1 ≤ t) (hz : z ≤ x) (ha : a ≤ g) :
    y * (a + b + z * a) ≤
      t * (y * a) + t * (y * b) + t * (y * a) + excess t g x y := by
  have hbase : y * (a + b) ≤ t * (y * a) + t * (y * b) := by
    rw [← mul_add, ← mul_add]
    exact le_mul_of_one_le_left' ht
  rw [mul_add, add_assoc (t * (y * a) + t * (y * b)), ← mul_assoc, mul_comm y z]
  refine add_le_add hbase ?_
  unfold excess
  split_ifs with hx
  · exact le_add_left (mul_le_mul' (mul_le_mul_left hz _) ha)
  · rw [add_zero, mul_assoc]
    exact mul_le_mul_left (hz.trans (le_of_not_gt hx)) _

private theorem volume_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Set Site) : ENNReal.ofReal (normalizedVolume L β A) ≤
      (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
  have hζ : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))
  rw [normalizedVolume, ENNReal.ofReal_div_of_pos hζ]
  exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _

private theorem marked_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℝ≥0∞) (Y N₁ N₂ : Test) {t g b u : ℝ≥0∞} (ht : 1 ≤ t) (ht' : t ≠ ⊤)
    (hn : ∀ A C, Disjoint A C → A.Nonempty → C.Nonempty → N₁ A C ≤ g)
    (h₁ : pairE L β d (fun A C => Y A C * N₁ A C) ≤ b)
    (h₂ : pairE L β d (fun A C => Y A C * N₂ A C) ≤ b)
    (htail : let Z := fun A : Set Site => (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
      pairE L β d (fun A C => excess t g (1 + Z A + Z C + Y A C) (Y A C)) ≤ u) :
    let Z := fun A => ENNReal.ofReal (normalizedVolume L β A)
    pairE L β d (fun A C => Y A C * (N₁ A C + N₂ A C + (Z A + Z C) * N₁ A C)) ≤
      t * b + t * b + t * b + u := by
  let Z' := fun A : Set Site => (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
  let R := fun A C => excess t g (1 + Z' A + Z' C + Y A C) (Y A C)
  let f := fun A C => Y A C * N₁ A C
  let k := fun A C => Y A C * N₂ A C
  refine le_trans (b := pairE L β d
    (fun A C => t * f A C + t * k A C + t * f A C + R A C)) ?_ ?_
  · refine pairE_mono_on fun ω C hC hne => ?_
    have hCn : C.Nonempty := by
      obtain ⟨x, rfl⟩ := hC
      exact ⟨x, mem_cluster_self ω x⟩
    have h := hn _ _ (pair_disjoint ω C hC hne) ⟨0, mem_cluster_self ω 0⟩ hCn
    refine cap_point ht ?_ h
    exact (add_le_add (volume_le hβ _) (volume_le hβ _)).trans
      ((add_le_add le_add_self le_rfl).trans le_self_add)
  · rw [pair_add hβ, pair_add hβ, pair_add hβ, pairE_const_mul _ ht' f, pairE_const_mul _ ht' k]
    have hf := mul_le_mul_right h₁ t
    exact add_le_add (add_le_add (add_le_add hf (mul_le_mul_right h₂ t)) hf) htail

private theorem combine {l B U : ℝ} (hl : 0 < l) (hB : 0 < B) (hU : 0 < U) (κ : ℝ) :
    let t := ENNReal.ofReal (l ^ (-(κ / 16)))
    let b := ENNReal.ofReal (B * l ^ (1 + 3 * κ / 8))
    t * b + t * b + t * b + ENNReal.ofReal (U * l ^ (1 + 5 * κ / 16)) =
      ENNReal.ofReal ((3 * B + U) * l ^ (1 + 5 * κ / 16)) := by
  intro t b
  have eq : t * b = ENNReal.ofReal (B * l ^ (1 + 5 * κ / 16)) := by
    unfold t b
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hl,
      show -(κ / 16) + (1 + 3 * κ / 8) = 1 + 5 * κ / 16 by ring]
  rw [eq, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Auxiliary1298

open Auxiliary1298 Auxiliary282

set_option linter.unusedVariables false in
/-- κ₀ is the value from cyc:weighted-contact-eq. Capping the volume weight at λ to the power minus κ₀
over sixteen leaves an error exponent of at least 5κ₀/16. -/
theorem volume_weighted_two_end_deficit_bound_of_inputs
    (h_first_two_end_deficit_pair_mean : ∀ (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Md (m : ℕ+) (A F : Set Site) :=
          finLift (fun A' => finLift (clockPairDeficit L β m A') F) A
        (∀ (A F : Finset Site), Disjoint A F → A.Nonempty → F.Nonempty →
          ∀ m : ℕ+, (m = 1 ∨ m = 2) →
            clockPairDeficit L β m A F ≤ attachRate L β 1 A * attachRate L β m F) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) =
          ENNReal.ofReal (pathDeficit L β 2 / (G ^ 3 * χ ^ 4)) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) ≤ ENNReal.ofReal (C * lam ^ (1 - ν)))
    (h_second_two_end_deficit_pair_mean : ∀ (ν : ℝ) (hν : 0 < ν) (j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cj > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let ζ := zetaReal L β
        let Md (m : ℕ+) (A F : Set Site) :=
          finLift (fun A' => finLift (clockPairDeficit L β m A') F) A
        (∀ h a a' : ℝ, 0 < h → 0 ≤ a' → a' ≤ a →
          a ^ 2 - a' ^ 2 ≤ 2 * h * ζ * (a - a') + (if h * ζ < a then a ^ 2 else 0)) ∧
        (∀ (A F : Finset Site), Disjoint A F → A.Nonempty → F.Nonempty →
          ∀ h : ℝ, 0 < h → clockPairDeficit L β 2 A F ≤
            2 * h * clockPairDeficit L β 1 A F + Cj * (G ^ 2)⁻¹ * h ^ (-(j : ℤ))) ∧
        pair (fun A F => ENNReal.ofReal (Md 2 A F)) ≤ ENNReal.ofReal (C * lam ^ (1 - ν)))
    (h_pair_weighted_attachment_contact_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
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
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Md (m : ℕ+) (A F : Set Site) :=
          ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let D := finLift (attachRateSum L β)
        let κ : ℝ := (1 / 250 : ℝ) / 8
        (∀ m : ℕ+, (m = 1 ∨ m = 2) →
          let bound := (pair (fun A F => Y A F ^ 2 * ENNReal.ofReal (D A * D F)) *
            pair (Md m)) ^ (1 / 2 : ℝ)
          pair (fun A F => Y A F * Md m A F) ≤ bound ∧
            bound ≤ ENNReal.ofReal (C * lam ^ (1 + 3 * κ / 8))) ∧
        pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
          ENNReal.ofReal (C * lam ^ (1 + 5 * κ / 16)) := by
  let k : ℝ := (1 / 250 : ℝ) / 8
  have hk : 0 < k := by unfold k; norm_num
  obtain ⟨C₁, hC₁, L₁, H₁⟩ := h_first_two_end_deficit_pair_mean (k / 4)
    (by positivity) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cj, -, C₂, hC₂, L₂, H₂⟩ := h_second_two_end_deficit_pair_mean (k / 4)
    (by positivity) 0 δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cw, hCw, Lw, Hw⟩ := h_pair_weighted_attachment_contact_bound
    δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Cq, -, Hq⟩ := h_joining_pair_moments_and_power_tails 1 zero_le_one
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨U, hU, Lu, Hu⟩ := Hq (1 + 5 * k / 16) (k / 16) 1 2
    (by positivity) (by positivity) zero_le_one (by norm_num) 0
  obtain ⟨Ls, Hs⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  let B := (Cw * (C₁ + C₂)) ^ (1 / 2 : ℝ)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨3 * B + U, by positivity, max (max (max L₁ L₂) (max Lw Lu)) (max Ls 1), ?_⟩
  intro L hL T hist β hβ hs hT
  have hL1 : 1 ≤ L := by omega
  have hG := flowG_pos_stopped hL1 hist hβ hs hT
  obtain ⟨hb, hl⟩ := Auxiliary269.lambda_le_of_stopped hL1 hist hβ hs hT
  have hl' := hl.trans (Hs L (by omega) hL1)
  have hpos := (Auxiliary269.stopped_facts hL1 hβ hb).2.1
  obtain ⟨hp, -, h₁⟩ := H₁ L (by omega) T hist β hβ hs hT
  have h₂ := (H₂ L (by omega) T hist β hβ hs hT).2.2
  have hw := Hw L (by omega) T hist β hβ hs hT
  have hu := (Hu L (by omega) T hist β hβ hs hT).2.2.2 one_pos
  intro Site G χ lam pair Y Md Z D κ
  let d := ENNReal.ofReal (G * χ ^ 2)
  let W := fun A F => ENNReal.ofReal (D A * D F)
  have hlam : 0 < lam := hpos
  have hX : pair (fun A F => Y A F ^ 2 * W A F) ≤ ENNReal.ofReal (Cw * lam ^ (1 + κ)) := by
    refine le_trans ?_ (le_add_self.trans hw)
    let S := fun A => 1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A
    refine pairE_mono_on (L := L) (β := β) (d := d)
      (f := fun A F => Y A F ^ 2 * W A F)
      (g := fun A F => Y A F ^ 2 * ENNReal.ofReal (S A * S F)) fun _ C _ _ => ?_
    exact mul_le_mul_right (weight_le L β _ C) _
  have hcs : ∀ m : ℕ+, (m = 1 ∨ m = 2) →
      let bound := (pair (fun A F => Y A F ^ 2 * W A F) * pair (Md m)) ^ (1 / 2 : ℝ)
      pair (fun A F => Y A F * Md m A F) ≤ bound ∧
        bound ≤ ENNReal.ofReal (B * lam ^ (1 + 3 * κ / 8)) := by
    intro m hm
    have hm' : pair (Md m) ≤ ENNReal.ofReal ((C₁ + C₂) * lam ^ (1 - κ / 4)) := by
      rcases hm with rfl | rfl
      · exact h₁.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (by positivity)))
      · exact h₂.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (by positivity)))
    refine ⟨weighted_cs hβ d Y W (Md m) (fun _ _ => ENNReal.ofReal_ne_top) ?_
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm'),
      cs_exponent κ hCw (add_pos hC₁ hC₂) hlam hX hm'⟩
    exact lift_le m W (fun A F hd ha hf => hp A F hd ha hf m hm) (rate_product hG m hm)
  constructor
  · intro m hm
    obtain ⟨h, h'⟩ := hcs m hm
    have hle : B ≤ 3 * B + U := by linarith
    exact ⟨h, h'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle
      (Real.rpow_nonneg hlam.le _)))⟩
  · have htail := tail_transfer hβ (zetaReal L β) (G * χ) d
      (ENNReal.ofReal (lam ^ (-(κ / 16)))) (ENNReal.ofReal (G ^ (-(2 : ℝ))))
      (ENNReal.ofReal (U * lam ^ (1 + 5 * κ / 16)))
      (fun μ hm => hu μ hm (fun i => Fin.elim0 i))
    have ht : 1 ≤ ENNReal.ofReal (lam ^ (-(κ / 16))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        hlam hl' (neg_nonpos.mpr (div_nonneg hk.le (by norm_num))))
    obtain ⟨ha, ha'⟩ := hcs 1 (Or.inl rfl)
    obtain ⟨hb, hb'⟩ := hcs 2 (Or.inr rfl)
    refine (marked_bound hβ d Y (Md 1) (Md 2) ht ENNReal.ofReal_ne_top ?_
      (ha.trans ha') (hb.trans hb') htail).trans_eq (combine hlam hB hU κ)
    exact lift_le 1 (fun _ _ => ENNReal.ofReal (G ^ (-(2 : ℝ))))
      (fun A F hd ha hf => hp A F hd ha hf 1 (Or.inl rfl)) (rate_crude hL1 hβ hG)

end Z6
