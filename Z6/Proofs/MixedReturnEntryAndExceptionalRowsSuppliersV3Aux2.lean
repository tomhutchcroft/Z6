module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux

/-!
# The eight tested rows from kernel bounds

From pointwise kernel bounds on the three arms (entry, bulk, error) and a tree-norm bound for
translation-invariant tests, the sum of the eight tested rows other than bulk-bulk is bounded by
explicit norms: Young at exponents 6/5 and 3/2 for the entry arm, Young at 1 and 2 for an error
column, and Hölder at 4 and 4/3 for an error row.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2525

variable {L : ℕ} {β : ℝ≥0} {m : ℕ}

/-- One tested row, from a bound of the row by the tested sum of a square-summable test. -/
theorem term_le (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) {cT X : ℝ}
    (tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (tested : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) (G : (Fin 6 → ℤ) → ℝ≥0∞)
    (hle : ∀ p, tested p ≤ κ * testedSum G p.1 p.2)
    (hG : (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal X) :
    (∫⁻ p, tested p ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal cT * ENNReal.ofReal X := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfin : ∀ x, G x < ⊤ := by
    intro x
    have h1 : G x ^ (2 : ℝ) ≤ ∑' z, G z ^ (2 : ℝ) := le_tsum (fun z => G z ^ (2 : ℝ)) x
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h2
    exact (h2.trans hG).trans_lt ENNReal.ofReal_lt_top
  calc (∫⁻ p, tested p ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ))
      ≤ (∫⁻ p, (κ * testedSum G p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun p => ?_) (by positivity)
        exact pow_le_pow_left' (hle p) m
    _ = κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) :=
        lintegral_const_mul_pow_root _ m hm hκ _
    _ ≤ ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := tree G hfin
    _ ≤ ENNReal.ofReal cT * ENNReal.ofReal X := mul_le_mul' le_rfl hG

/-- The column test of an arm. -/
noncomputable def colTest (L : ℕ) (c : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (interaction L x) * c (z - x)

theorem colTest_apply (L : ℕ) (c : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    colTest L c z = ∑' x, ENNReal.ofReal (interaction L x) * c (z - x) := by
  rw [colTest]

theorem colTest_mono (L : ℕ) {c c' : (Fin 6 → ℤ) → ℝ≥0∞} (h : ∀ y, c y ≤ c' y)
    (z : Fin 6 → ℤ) : colTest L c z ≤ colTest L c' z := by
  simp_rw [colTest_apply]
  exact tsum_le_tsum fun _ => mul_le_mul' le_rfl (h _)

theorem colTest_norm (L : ℕ) (hJ : ∑' x, ENNReal.ofReal (interaction L x) ≤ 1)
    (c : (Fin 6 → ℤ) → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' z, colTest L c z ^ q) ^ (1 / q) ≤ (∑' u, c u ^ q) ^ (1 / q) := by
  simp_rw [colTest_apply]
  refine (conv_young_one _ c hq).trans ?_
  calc (∑' x, ENNReal.ofReal (interaction L x)) * (∑' u, c u ^ q) ^ (1 / q)
      ≤ 1 * (∑' u, c u ^ q) ^ (1 / q) := mul_le_mul' hJ le_rfl
    _ = _ := one_mul _

theorem rowTest_norm (L : ℕ) (hJ : ∑' x, ENNReal.ofReal (interaction L x) ≤ 1)
    (F : (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' z, rowTest L F z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ (∑' u, F u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := corr_young (fun a => ENNReal.ofReal (interaction L a)) F (p := 1) (q := 2) (r := 2)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  simp only [ENNReal.rpow_one, div_one] at h
  simp_rw [rowTest_apply]
  refine h.trans ?_
  calc (∑' u, ENNReal.ofReal (interaction L u)) * (∑' u, F u ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ 1 * (∑' u, F u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := mul_le_mul' hJ le_rfl
    _ = _ := one_mul _

/-- A row with a translation-invariant kernel bound. -/
theorem termR1 (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) {cT X : ℝ}
    (hκdef : κ = ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2)
    (tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hJ : ∑' x, ENNReal.ofReal (interaction L x) ≤ 1)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (c Kr Kc : (Fin 6 → ℤ) → ℝ≥0∞)
    (hr : ∀ C a x, ρ C a x ≤ Kr (x - a)) (hc : ∀ y, c y ≤ Kc y)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1 + 1 / 2)
    (hX : (∑' u, Kr u ^ p) ^ (1 / p) * (∑' u, Kc u ^ q) ^ (1 / q) ≤ ENNReal.ofReal X) :
    (∫⁻ p, sourceRowRate L β ρ (colTest L c) p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal cT * ENNReal.ofReal X := by
  set F : (Fin 6 → ℤ) → ℝ≥0∞ := fun y => ∑' u, Kr u * colTest L Kc (u + y) with hFdef
  refine term_le hm hκ tree _ (rowTest L F) (fun pt => ?_) ?_
  · rw [hκdef]
    refine sourceRowRate_le_testedSum L β ρ _ F (fun C a w => ?_) pt.1 pt.2
    calc ∑' x, ρ C a x * colTest L c (x - w)
        ≤ ∑' x, Kr (x - a) * colTest L Kc (x - w) :=
          tsum_le_tsum fun x => mul_le_mul' (hr C a x) (colTest_mono L hc _)
      _ = F (a - w) := by
          rw [hFdef, ← (Equiv.addRight a).tsum_eq]
          refine tsum_congr fun u => ?_
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          congr 2
          abel
  · refine (rowTest_norm L hJ F).trans ?_
    refine le_trans ?_ hX
    have hy := corr_young Kr (colTest L Kc) hp hq (r := 2) (by norm_num) hpq
    refine hy.trans (mul_le_mul' le_rfl ?_)
    exact colTest_norm L hJ Kc hq

/-- An error row: the row is at most the geometric mean of a translation-invariant kernel and a
square-summable error. -/
theorem termR2 (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) {cT X e : ℝ}
    (hκdef : κ = ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2)
    (tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hJ : ∑' x, ENNReal.ofReal (interaction L x) ≤ 1)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (c K : (Fin 6 → ℤ) → ℝ≥0∞)
    (E : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hr : ∀ C a x, ρ C a x ≤ K (x - a)) (hrE : ∀ C a x, ρ C a x ≤ E C a x)
    (hE : ∀ C a, (∑' x, E C a x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e)
    (hc : ∀ y, c y ≤ K y) (hK1 : ∑' u, K u ≤ 1)
    (hX : ENNReal.ofReal e ^ (1 / 2 : ℝ) * (∑' u, K u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal X) :
    (∫⁻ p, sourceRowRate L β ρ (colTest L c) p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal cT * ENNReal.ofReal X := by
  set g := colTest L K with hg
  set F : (Fin 6 → ℤ) → ℝ≥0∞ := fun y => ENNReal.ofReal e ^ (1 / 2 : ℝ) *
    (∑' u, K u ^ (2 / 3 : ℝ) * g (u + y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) with hFdef
  refine term_le hm hκ tree _ (rowTest L F) (fun pt => ?_) ?_
  · rw [hκdef]
    refine sourceRowRate_le_testedSum L β ρ _ F (fun C a w => ?_) pt.1 pt.2
    have hpt : ∀ x, ρ C a x ≤ K (x - a) ^ (1 / 2 : ℝ) * E C a x ^ (1 / 2 : ℝ) := by
      intro x
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have h := ENNReal.rpow_le_rpow (mul_le_mul' (hr C a x) (hrE C a x))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine le_trans (le_of_eq ?_) h
      rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hE4 : (∑' x, E C a x ^ (2 : ℝ)) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal e ^ (1 / 2 : ℝ) := by
      have := ENNReal.rpow_le_rpow (hE C a) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at this
    calc ∑' x, ρ C a x * colTest L c (x - w)
        ≤ ∑' x, K (x - a) ^ (1 / 2 : ℝ) * E C a x ^ (1 / 2 : ℝ) * g (x - w) :=
          tsum_le_tsum fun x => mul_le_mul' (hpt x) (colTest_mono L hc _)
      _ ≤ (∑' x, E C a x ^ (2 : ℝ)) ^ (1 / 4 : ℝ) *
            (∑' x, K (x - a) ^ (2 / 3 : ℝ) * g (x - w) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
          have := tsum_sqrt_holder (fun x => K (x - a)) (E C a) (fun x => g (x - w))
          simpa only using this
      _ ≤ F (a - w) := by
          rw [hFdef]
          refine mul_le_mul' hE4 (le_of_eq ?_)
          congr 1
          rw [← (Equiv.addRight a).tsum_eq]
          refine tsum_congr fun u => ?_
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          congr 3
          abel
  · refine (rowTest_norm L hJ F).trans ?_
    refine le_trans ?_ hX
    have hc' : ∑' y, F y ^ (2 : ℝ) = (ENNReal.ofReal e ^ (1 / 2 : ℝ)) ^ (2 : ℝ) *
        ∑' y, ((∑' u, K u ^ (2 / 3 : ℝ) * g (u + y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) ^ (2 : ℝ) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [hc', ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    refine mul_le_mul' le_rfl ((err_test_norm K g).trans ?_)
    calc (∑' u, K u) ^ (1 / 2 : ℝ) * (∑' u, g u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
        ≤ 1 * (∑' u, g u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
          refine mul_le_mul' ?_ le_rfl
          simpa using ENNReal.rpow_le_rpow hK1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ ≤ (∑' u, K u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [one_mul]
          have := colTest_norm L hJ K (q := 4 / 3) (by norm_num)
          rwa [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at this

/-- The eight tested rows other than bulk-bulk, from kernel bounds on the three arms. -/
theorem rows_sum_le (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) {cT a0 b e : ℝ} (hcT : 0 ≤ cT)
    (ha0 : 0 ≤ a0) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hκdef : κ = ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2)
    (tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hJ : ∑' x, ENNReal.ofReal (interaction L x) ≤ 1)
    (arm : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (K₀ K₁ : (Fin 6 → ℤ) → ℝ≥0∞)
    (E : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (h0 : ∀ A x y, arm 0 A x y ≤ K₀ (y - x)) (h1 : ∀ i A x y, arm i A x y ≤ K₁ (y - x))
    (h2 : ∀ A x y, arm 2 A x y ≤ E A x y) (hK : ∀ y, K₀ y ≤ K₁ y)
    (n1K1 : ∑' y, K₁ y ≤ 1) (n1K0 : ∑' y, K₀ y ≤ ENNReal.ofReal a0)
    (n32 : (∑' y, K₁ y ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) ≤ ENNReal.ofReal b)
    (nE : ∀ A x, (∑' y, E A x y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e) :
    (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
      (∫⁻ p, sourceRowRate L β (arm i)
        (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z - x)) p.1 p.2 ^ m
          ∂rootedLaw L β) ^ (1 / (m : ℝ))) ≤
      ENNReal.ofReal (cT * (3 * (a0 ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * b) + 2 * e +
        3 * (e ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ)))) := by
  have hcol : ∀ j : Fin 3, (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z - x))
      = colTest L (arm j ∅ 0) := fun j => funext fun z => (colTest_apply L _ z).symm
  simp only [hcol]
  set A := a0 ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * b
  set B := e ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ)
  have hc1 : ∀ j y, arm j ∅ 0 y ≤ K₁ y := fun j y => by simpa using h1 j ∅ 0 y
  have hc2 : ∀ y, arm 2 ∅ 0 y ≤ E ∅ 0 y := fun y => h2 ∅ 0 y
  have hc0 : ∀ y, arm 0 ∅ 0 y ≤ K₀ y := fun y => by simpa using h0 ∅ 0 y
  have n32' : (∑' y, K₀ y ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) ≤ ENNReal.ofReal b :=
    le_trans (ENNReal.rpow_le_rpow (tsum_le_tsum fun y =>
      ENNReal.rpow_le_rpow (hK y) (by norm_num)) (by norm_num)) n32
  have n65 := norm65_le K₀ ha0 hb n1K0 n32'
  have n43 := norm43_le K₁ zero_le_one hb (by simpa using n1K1) n32
  rw [Real.one_rpow, one_mul] at n43
  have hA1 : (∑' u, K₀ u ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5) : ℝ) *
      (∑' u, K₁ u ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) ≤ ENNReal.ofReal A := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' n65 n32
  have hA2 : (∑' u, K₁ u ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) *
      (∑' u, K₀ u ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5) : ℝ) ≤ ENNReal.ofReal A := by
    rw [mul_comm]; exact hA1
  have hE1 : ∀ i : Fin 3, (∑' u, K₁ u ^ (1 : ℝ)) ^ (1 / 1 : ℝ) *
      (∑' u, E ∅ 0 u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e := by
    intro _
    simp only [ENNReal.rpow_one, div_one]
    calc (∑' u, K₁ u) * (∑' u, E ∅ 0 u ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ 1 * ENNReal.ofReal e := mul_le_mul' n1K1 (nE ∅ 0)
      _ = _ := one_mul _
  have hB : ENNReal.ofReal e ^ (1 / 2 : ℝ) * (∑' u, K₁ u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal B := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg he (by norm_num)]
    refine mul_le_mul' le_rfl ?_
    rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at n43
    exact n43
  have t00 := termR1 hm hκ hκdef tree hJ (arm 0) (arm 0 ∅ 0) K₀ K₁ h0 (hc1 0)
    (p := 6 / 5) (q := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hA1
  have t01 := termR1 hm hκ hκdef tree hJ (arm 0) (arm 1 ∅ 0) K₀ K₁ h0 (hc1 1)
    (p := 6 / 5) (q := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hA1
  have t10 := termR1 hm hκ hκdef tree hJ (arm 1) (arm 0 ∅ 0) K₁ K₀ (h1 1) hc0
    (p := 3 / 2) (q := 6 / 5) (by norm_num) (by norm_num) (by norm_num) hA2
  have t02 := termR1 hm hκ hκdef tree hJ (arm 0) (arm 2 ∅ 0) K₁ (E ∅ 0) (h1 0) hc2
    (p := 1) (q := 2) le_rfl (by norm_num) (by norm_num) (hE1 0)
  have t12 := termR1 hm hκ hκdef tree hJ (arm 1) (arm 2 ∅ 0) K₁ (E ∅ 0) (h1 1) hc2
    (p := 1) (q := 2) le_rfl (by norm_num) (by norm_num) (hE1 1)
  have t2 : ∀ j : Fin 3, _ := fun j => termR2 hm hκ hκdef tree hJ (arm 2) (arm j ∅ 0) K₁ E
    (h1 2) h2 nE (hc1 j) n1K1 hB
  have hA : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have p1 : 0 ≤ cT * A := mul_nonneg hcT hA
  have p2 : 0 ≤ cT * e := mul_nonneg hcT he
  have p3 : 0 ≤ cT * B := mul_nonneg hcT hB0
  have key : ENNReal.ofReal (cT * A) + ENNReal.ofReal (cT * A) + ENNReal.ofReal (cT * e) +
      (ENNReal.ofReal (cT * A) + 0 + ENNReal.ofReal (cT * e)) + (ENNReal.ofReal (cT * B) +
        ENNReal.ofReal (cT * B) + ENNReal.ofReal (cT * B)) =
      ENNReal.ofReal (cT * (3 * A + 2 * e + 3 * B)) := by
    rw [add_zero, ← ENNReal.ofReal_add p1 p1, ← ENNReal.ofReal_add (add_nonneg p1 p1) p2,
      ← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add p3 p3,
      ← ENNReal.ofReal_add (add_nonneg p3 p3) p3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg p1 p1) p2) (add_nonneg p1 p2),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg p1 p1) p2) (add_nonneg p1 p2))
        (add_nonneg (add_nonneg p3 p3) p3)]
    congr 1
    ring
  have hsum : ∀ f : Fin 3 → Fin 3 → ℝ≥0∞,
      (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else f i j) =
        f 0 0 + f 0 1 + f 0 2 + (f 1 0 + 0 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
    intro f
    simp only [Fin.sum_univ_three]
    rfl
  refine le_trans (le_of_eq (hsum (fun i j => (∫⁻ p, sourceRowRate L β (arm i)
    (colTest L (arm j ∅ 0)) p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ))))) ?_
  rw [← key]
  simp only [ENNReal.ofReal_mul hcT]
  gcongr
  all_goals first | exact t2 0 | exact t2 1 | exact t2 2

end Auxiliary2525
end Z6
