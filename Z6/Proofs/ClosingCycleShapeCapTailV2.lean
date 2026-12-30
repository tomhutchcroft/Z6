module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters

/-!
# Tail of the closing cycle shape cap

The switched two-contact test retains the inverse volume until it is combined with the power of
the scaled pivotal distance.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private theorem positive_at_entry {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (ht : entryS0 L ≤ flowTime L β) : 0 < β := by
  by_contra! h
  have hz : β = 0 := le_antisymm h zero_le
  have htzero : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hentry : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hentry.not_ge (by simpa only [hz, NNReal.coe_zero, htzero] using ht)

private theorem clock_pos {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ₀ : 0 < β)
    (hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    {δ : ℝ} (hδ : δ ≤ 1e-8) (hg : |gRate L β / flowLambda L β + 3| ≤ δ) :
    0 < clockScale L β := by
  have hG : 0 < flowG L β := by
    refine (flowG_nonneg hβ).lt_of_ne' fun hzero => ?_
    have hgzero : gRate L β = 0 := by
      rw [gRate, timeDeriv_eq _ (NNReal.coe_nonneg _) hβ, hzero, zero_mul, div_zero]
    rw [hgzero, zero_div, zero_add, abs_of_nonneg (by norm_num)] at hg
    linarith
  have hJ := entryJ_pos hL
  have he := Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ₀) hJ)
  exact div_pos (mul_pos hG (chiReal_pos hβ)) (div_pos hJ (sub_pos.mpr he))

private theorem cap_tail_bound {z x Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 ≤ z ^ 2 * x - min (z ^ 2 * x) (Λ * z ^ 2) ∧
    z ^ 2 * x - min (z ^ 2 * x) (Λ * z ^ 2) ≤ Λ⁻¹ * (z ^ 2 * x ^ 2) := by
  constructor
  · exact sub_nonneg.mpr (min_le_left _ _)
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [mul_comm Λ, ← mul_min_of_nonneg _ _ (sq_nonneg z), ← mul_sub]
  have h : x - min x Λ ≤ Λ⁻¹ * x ^ 2 := by
    by_cases hx : x ≤ Λ
    · rw [min_eq_left hx, sub_self]
      exact mul_nonneg (inv_nonneg.mpr hΛ₀.le) (sq_nonneg x)
    · have hxΛ : Λ ≤ x := le_of_not_ge hx
      have hx₀ := hΛ₀.le.trans hxΛ
      rw [min_eq_right hxΛ, inv_mul_eq_div]
      apply (le_div_iff₀ hΛ₀).2
      have hm := mul_le_mul_of_nonneg_left hxΛ hx₀
      nlinarith [sq_nonneg Λ]
  calc
    z ^ 2 * (x - min x Λ) ≤ z ^ 2 * (Λ⁻¹ * x ^ 2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg z)
    _ = _ := by ring

private theorem sum_coincident_marks {R : ℕ} [NeZero R] (A : Fin R → Set (Fin 6 → ℤ)) :
    (∏ j, ((A j).encard : ℝ≥0∞) ^ markVector [0, 0] j) =
      ((A 0).encard : ℝ≥0∞) ^ 2 := by
  classical
  rw [Finset.prod_eq_single (0 : Fin R)]
  · simp [markVector]
  · intro j _ hj
    simp [markVector, Ne.symm hj]
  · simp

private theorem volume_weight {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β)
    (x : Finset (Fin 6 → ℤ) → ℝ) (A : Set (Fin 6 → ℤ)) :
    (A.encard : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((finLift x A) ^ 2) =
      ENNReal.ofReal (zetaReal L β ^ 2) *
        finLift (fun B => ENNReal.ofReal (normalizedVolume L β B ^ 2 * (x B) ^ 2)) A := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [finLift_coe, normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [hζ.ne']
  · simp [finLift, hA]

private theorem lift_volume_weight (L : ℕ) (β : ℝ≥0)
    (x : Finset (Fin 6 → ℤ) → ℝ) (A : Set (Fin 6 → ℤ)) :
    finLift (fun B => normalizedVolume L β B ^ 2 * (x B) ^ 2) A =
      normalizedVolume L β A ^ 2 * (finLift x A) ^ 2 := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [finLift_coe]
  · simp [finLift, hA]

private theorem volume_sq_div_self (z t : ℝ) : z ^ 2 * t ^ 2 / z = z * t ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · field_simp [hz]

private theorem switched_weight_le (q p : ℕ) {n a b : ℝ}
    (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℝ) :
    ENNReal.ofReal (n ^ q)⁻¹ * (p.choose q : ℝ≥0∞) *
        ENNReal.ofReal (a / b) * ENNReal.ofReal (v ^ 2) ≤
      ENNReal.ofReal (a * v ^ 2 * b ^ ((q : ℝ) / 2 - 1) *
        ((p : ℝ) / (n * Real.sqrt b)) ^ q) := by
  by_cases hz : b = 0
  · simp only [hz, div_zero, ENNReal.ofReal_zero, mul_zero, zero_mul, zero_le]
  have hc : (p.choose q : ℝ≥0∞) ≤ ENNReal.ofReal ((p : ℝ) ^ q) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← Nat.cast_pow]
    exact_mod_cast Nat.choose_le_pow p q
  calc
    _ ≤ ENNReal.ofReal (n ^ q)⁻¹ * ENNReal.ofReal ((p : ℝ) ^ q) *
          ENNReal.ofReal (a / b) * ENNReal.ofReal (v ^ 2) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc) le_rfl) le_rfl
    _ = ENNReal.ofReal (((p : ℝ) / n) ^ q * (a / b) * v ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) _)
        (div_nonneg ha hb)), ENNReal.ofReal_mul (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) _),
        div_pow, ENNReal.ofReal_div_of_pos (pow_pos hn _), ENNReal.div_eq_inv_mul,
        ENNReal.ofReal_inv_of_pos (pow_pos hn _)]
    _ = _ := by
      congr 1
      have hb₀ : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
      have hs : Real.sqrt b ^ q = b ^ ((q : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hb]
        congr 1
        ring
      simp only [div_pow, mul_pow, hs, Real.rpow_sub_one hz]
      field_simp [hz, hn.ne', (Real.rpow_pos_of_pos hb₀ _).ne']

private theorem polynomial_weight_bound {L : ℕ} {β : ℝ≥0}
    (hζ : 0 < zetaReal L β) {R q : ℕ} (hq : q = R - 2) (hR : 4 ≤ R)
    {x : Finset (Fin 6 → ℤ) → ℝ}
    (hx : x ∈ ({(fun B : Finset (Fin 6 → ℤ) => normalizedVolume L β B),
        shapeSpread L β} : Set (Finset (Fin 6 → ℤ) → ℝ)))
    (A F : Set (Fin 6 → ℤ)) {p : ℝ} (hp : 0 ≤ p) :
    normalizedVolume L β A * (finLift x A) ^ 2 *
        normalizedVolume L β F ^ ((q : ℝ) / 2 - 1) * p ^ q ≤
      (1 + normalizedVolume L β A) ^ (3 : ℕ) *
        (1 + finLift (shapeSpread L β) A) ^ (2 : ℕ) *
        (1 + normalizedVolume L β F) ^ R * (1 + p) ^ q := by
  have hz (B : Set (Fin 6 → ℤ)) : 0 ≤ normalizedVolume L β B :=
    div_nonneg ENNReal.toReal_nonneg hζ.le
  have hZA := hz A
  have hZF := hz F
  have hspread : 0 ≤ finLift (shapeSpread L β) A := by
    unfold finLift
    split_ifs
    · unfold shapeSpread
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (sq_nonneg _) (xiSqReal_nonneg L β))
    · exact le_rfl
  have hvol : normalizedVolume L β A ≤ 1 + normalizedVolume L β A := by linarith
  have hone : 1 ≤ 1 + normalizedVolume L β A := by linarith
  have h₁ : normalizedVolume L β A * (finLift x A) ^ 2 ≤
      (1 + normalizedVolume L β A) ^ (3 : ℕ) *
        (1 + finLift (shapeSpread L β) A) ^ (2 : ℕ) := by
    by_cases hA : A.Finite
    · have hx' : x = (fun B : Finset (Fin 6 → ℤ) => normalizedVolume L β B) ∨
          x = shapeSpread L β := by
        simpa only [mem_insert_iff, mem_singleton_iff] using hx
      rcases hx' with rfl | rfl
      · have hlift : finLift (fun B : Finset (Fin 6 → ℤ) => normalizedVolume L β B) A =
            normalizedVolume L β A := by
          rw [← hA.coe_toFinset, finLift_coe]
        rw [hlift, ← pow_succ']
        exact (pow_le_pow_left₀ hZA hvol _).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith) (n := 2)))
      · have h₃ : normalizedVolume L β A ≤ (1 + normalizedVolume L β A) ^ (3 : ℕ) :=
          hvol.trans (le_self_pow₀ hone (by decide))
        exact mul_le_mul h₃ (pow_le_pow_left₀ hspread (by linarith) _)
          (sq_nonneg _) (by positivity)
    · simpa only [finLift, dite_eq_right hA, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        (show 0 ≤ (1 + normalizedVolume L β A) ^ (3 : ℕ) *
          (1 + finLift (shapeSpread L β) A) ^ (2 : ℕ) by positivity)
  have hq₀ : (2 : ℕ) ≤ q := by omega
  have hqR : q ≤ R := by omega
  have hq₀' : (2 : ℝ) ≤ q := by exact_mod_cast hq₀
  have hqR' : (q : ℝ) ≤ R := by exact_mod_cast hqR
  have h₂ : normalizedVolume L β F ^ ((q : ℝ) / 2 - 1) ≤
      (1 + normalizedVolume L β F) ^ R := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hZF (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  exact mul_le_mul (mul_le_mul h₁ h₂ (Real.rpow_nonneg hZF _) (by positivity))
    (pow_le_pow_left₀ hp (by linarith) _) (pow_nonneg hp _) (by positivity)

theorem closing_cycle_shape_cap_tail_of_inputs_v2
    (h_double_mark_cycle_switching :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ₀ : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞),
    let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
          rootBracket L β (fun ω K =>
            ∑' q : cycleTuples r ω K, cycleWeight L q.val *
              (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
            ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
    let contacts := fun
            (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A C v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
          (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    cycle (markVector [0, 0])
        (fun q => g (q 0) (⋃ j : {j : Fin r // j ≠ 0}, q j)) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H _ _ _ y =>
        ENNReal.ofReal (nχ ^ (r - 2))⁻¹ * ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
          ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β H) * g A H))
    (h_polynomial_tests_of_one_and_two_contacts :
      ∀ (ε : ℝ) (_hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) ∧
        one (fun ω A F c y => Y A F * g ω A F c y) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)))
    (h_capped_closing_cycle_trace_bound :
      ∀ (m : ℕ) (_inst : NeZero m) (_hm : 2700 ≤ 2 * m) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ d > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ ≥ (1 : ℝ),
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let g := ContactGraph.cycle m
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let marks := markVector [root, root]
        ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
            (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
          let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
          let F : LabelledTest g marks := fun _ A _ _ =>
            ENNReal.ofReal (min (Φ (A root)) (Λ * Z (A root) ^ 2) / Z (A root) ^ 2)
          let p := fun k => profilePsi k ^ (2 * m - 1)
          E < ⊤ ∧ Integrable p omegaMeasure ∧
          ∫ k, p k ∂omegaMeasure = cycleConst (2 * m - 3) ∧
          exposureIe L β g root marks F ≤
            2 * E.toReal * cycleConst (2 * m - 3) + C * Λ * flowLambda L β ^ d)
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (he : Even R)
    (ε δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hε : 0 < ε) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let U := cycleUnitU L β R
        let lam := flowLambda L β
        let q := R - 2
        let contacts := fun (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
            (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        (∀ Λ ≥ (1 : ℝ), ∀ A : Finset (Fin 6 → ℤ),
          min (Z A ^ 2) (Λ * Z A ^ 2) = Z A ^ 2 ∧
          (∀ x ∈ ({Z A, shapeSpread L β A} : Set ℝ),
            0 ≤ Z A ^ 2 * x - min (Z A ^ 2 * x) (Λ * Z A ^ 2) ∧
            Z A ^ 2 * x - min (Z A ^ 2 * x) (Λ * Z A ^ 2) ≤ Λ⁻¹ * (Z A ^ 2 * x ^ 2))) ∧
        ∀ x ∈ ({Z, shapeSpread L β} : Set (Finset (Fin 6 → ℤ) → ℝ)),
          let Ψ := fun A => Z A ^ 2 * (x A) ^ 2
          let integral := contacts (fun ω A F _ _ _ y =>
            let ZA := normalizedVolume L β A
            let ZF := normalizedVolume L β F
            let ratio := (pivotalDist ω (y 0) (y 1) : ℝ) / (clockScale L β * Real.sqrt ZF)
            ENNReal.ofReal (finLift Ψ A / ZA * ZF ^ ((q : ℝ) / 2 - 1) * ratio ^ q))
          closingCycleFunctional L β R (fun A => ENNReal.ofReal (Ψ A)) / ENNReal.ofReal U ≤
            integral / ENNReal.ofReal lam ∧
          integral / ENNReal.ofReal lam ≤ ENNReal.ofReal (C * lam ^ (-ε)) := by
  classical
  -- The trace exponent determines the choice of ε in the later closure theorem.
  have _ := h_capped_closing_cycle_trace_bound
  have _ := he
  let q := R - 2
  obtain ⟨C, hC, L₀, hpoly⟩ :=
    h_polynomial_tests_of_one_and_two_contacts ε hε 3 2 R q δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C, hC, max 1 L₀, ?_⟩
  intro L hL T hhist β hβ hs hT Z U lam q' contacts
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hβ₀ := positive_at_entry hL₁ hs
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hl : 0 < flowLambda L β := flowLambda_pos hL₁ (NNReal.coe_pos.2 hβ₀) hsub
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have : 0 ≤ entryS0 L := by unfold entryS0; positivity
    linarith
  have hg := (hhist.1.2.2.2 β (NNReal.coe_nonneg _) hsub hs' hT).1
  have hn := clock_pos hL₁ hβ₀ hsub hδ hg
  have hζ : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hz (B : Set (Fin 6 → ℤ)) : 0 ≤ normalizedVolume L β B :=
    div_nonneg ENNReal.toReal_nonneg hζ.le
  constructor
  · intro Λ hΛ A
    exact ⟨min_eq_left (le_mul_of_one_le_left (sq_nonneg _) hΛ),
      fun x _ => cap_tail_bound hΛ⟩
  intro x hx Ψ integral
  let ratio (ω : Bond → Bool) (F : Set (Fin 6 → ℤ)) (Y : Fin 2 → Fin 6 → ℤ) :=
    (pivotalDist ω (Y 0) (Y 1) : ℝ) / (clockScale L β * Real.sqrt (normalizedVolume L β F))
  let tailTest (ω : Bond → Bool) (A F : Set (Fin 6 → ℤ)) (_v _w : Fin 6 → ℤ)
      (_X Y : Fin 2 → Fin 6 → ℤ) :=
    ENNReal.ofReal (finLift Ψ A / normalizedVolume L β A *
      normalizedVolume L β F ^ ((q : ℝ) / 2 - 1) * ratio ω F Y ^ q)
  have htest (A : Set (Fin 6 → ℤ)) :
      finLift Ψ A / normalizedVolume L β A =
        normalizedVolume L β A * (finLift x A) ^ 2 := by
    dsimp only [Ψ, Z]
    rw [lift_volume_weight, volume_sq_div_self]
  have hcontacts {f g : _} (hfg : ∀ ω A F v w X Y, f ω A F v w X Y ≤ g ω A F v w X Y) :
      contacts f ≤ contacts g := by
    dsimp only [contacts, rootBracket]
    refine ENNReal.div_le_div_right (lintegral_mono fun ω =>
      ENNReal.div_le_div_right ?_ _) _
    refine tsum_le_tsum fun F => tsum_le_tsum fun v =>
      tsum_le_tsum fun w => tsum_le_tsum fun X =>
        tsum_le_tsum fun Y => mul_le_mul' le_rfl (hfg ω _ F.val v w _ _)
  constructor
  · have hswitch := h_double_mark_cycle_switching L hL₁ β hβ₀ hβ R (inferInstance)
        (by omega) (fun A _ => ENNReal.ofReal ((finLift x A) ^ 2))
    dsimp only at hswitch
    have hmarks : (∑ j : Fin R, markVector [0, 0] j) = 2 := sum_markVector [0, 0]
    simp only [hmarks, Nat.cast_ofNat, sub_self, zpow_zero, mul_one, sum_coincident_marks,
      mul_assoc, volume_weight hζ] at hswitch
    let switchedTest (ω : Bond → Bool) (A F : Set (Fin 6 → ℤ)) (_v _w : Fin 6 → ℤ)
        (_X Y : Fin 2 → Fin 6 → ℤ) :=
      ENNReal.ofReal (clockScale L β ^ q)⁻¹ *
        ((pivotalDist ω (Y 0) (Y 1)).choose q : ℝ≥0∞) *
        ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
        ENNReal.ofReal ((finLift x A) ^ 2)
    have heq : closingCycleFunctional L β R (fun A => ENNReal.ofReal (Ψ A)) /
        ENNReal.ofReal U = (ENNReal.ofReal lam)⁻¹ * contacts switchedTest := by
      simpa only [closingCycleFunctional, switchedTest, contacts, clockScale, switchingFactor,
        U, Ψ, Z, q, lam, mul_assoc] using hswitch
    change _ ≤ contacts tailTest / ENNReal.ofReal lam
    rw [heq, (ENNReal.div_eq_inv_mul : contacts tailTest / ENNReal.ofReal lam = _)]
    refine mul_le_mul' le_rfl (hcontacts (f := switchedTest) (g := tailTest) ?_)
    intro ω A F _ _ _ Y
    dsimp only [switchedTest, tailTest, ratio]
    rw [htest]
    exact switched_weight_le q (pivotalDist ω (Y 0) (Y 1)) hn (hz A) (hz F) _
  · let polyTest (ω : Bond → Bool) (A F : Set (Fin 6 → ℤ)) (_v _w : Fin 6 → ℤ)
        (_X Y : Fin 2 → Fin 6 → ℤ) :=
      ENNReal.ofReal ((1 + normalizedVolume L β A) ^ (3 : ℕ) *
        (1 + finLift (shapeSpread L β) A) ^ (2 : ℕ) *
        (1 + normalizedVolume L β F) ^ R * (1 + ratio ω F Y) ^ q)
    have hbound : contacts polyTest ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) :=
      (hpoly L ((le_max_right _ _).trans hL) T hhist β hβ hs hT).1
    change contacts tailTest / ENNReal.ofReal lam ≤ _
    refine (ENNReal.div_le_div_right ((hcontacts (f := tailTest) (g := polyTest) ?_).trans
      hbound) _).trans ?_
    · intro ω A F _ _ _ Y
      dsimp only [tailTest, polyTest, ratio]
      rw [htest]
      apply ENNReal.ofReal_le_ofReal
      exact polynomial_weight_bound hζ rfl (by omega) hx A F
        (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hn.le (Real.sqrt_nonneg _)))
    · rw [← ENNReal.ofReal_div_of_pos hl]
      apply le_of_eq
      congr 1
      change C * flowLambda L β ^ (1 - ε) / flowLambda L β = _
      rw [show 1 - ε = -ε + 1 by ring, Real.rpow_add hl, Real.rpow_one, ← mul_assoc,
        mul_div_cancel_right₀ _ hl.ne']

end Z6

end
