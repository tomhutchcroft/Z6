module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux2
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux3
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux4
import Z6.Proofs.CommonBoundaryBulkArmNormsAux
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
import Z6.Bridge.Law

/-!
# All rows of the three-arm test but the bulk-bulk-bulk one

With the arm majorants (entry kernel, bulk two-point function, and the minimum of the bulk
two-point function and the exceptional error) every row other than the bulk-bulk-bulk row has
`L^100` size at most `C_T ‖φ‖² U² (F₀ + F₁) G`, where `U` bounds the kernels at exponents in `[1,
3/2]`, `F₀`, `F₁` are the norms of the two parts of the marked kernel and `G` is the gain of the
entry or the exceptional kernel.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2630

/-- The scaled norm at exponent one of a nonnegative summable kernel. -/
theorem sn_one_le (L : ℕ) (β : ℝ≥0) {f : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfs : Summable f) {M : ℝ} (hM : ∑' x, f x ≤ M) :
    scaledNorm L β 1 f ≤ ENNReal.ofReal M := by
  rw [Auxiliary2479.scaledNorm_one_eq]
  have : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x => Real.eNorm_of_nonneg (hf0 x)
  simp only [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfs]
  exact ENNReal.ofReal_le_ofReal hM

/-- Norms at all exponents in `[1, 3/2]` from the mass and the `3/2` norm. -/
theorem good_of (L : ℕ) (β : ℝ≥0) {f : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfs : Summable f) {U : ℝ} (hU : 0 ≤ U) (hM : ∑' x, f x ≤ U)
    (h32 : scaledNorm L β (ENNReal.ofReal (3 / 2)) f ≤ ENNReal.ofReal U) :
    ∀ x : ℝ, 2 / 3 ≤ x → x ≤ 1 → scaledNorm L β (ENNReal.ofReal x⁻¹) f ≤ ENNReal.ofReal U := by
  intro x hx1 hx2
  have hx0 : 0 < x := by linarith
  refine sn_le_of_32 L β f hU (sn_one_le L β hf0 hfs hM) h32 ((one_le_inv₀ hx0).2 hx2) ?_
  rw [inv_le_comm₀ hx0 (by norm_num)]
  norm_num
  linarith

/-- One application of the chain with reciprocal exponents. -/
theorem chain_inv (L : ℕ) (β : ℝ≥0) {ia ic if_ im ir : ℝ} (hia : 0 < ia) (hia1 : ia ≤ 1)
    (hic : 0 < ic) (hic1 : ic ≤ 1) (hif : 0 < if_) (hif1 : if_ ≤ 1) (him : 0 < im)
    (him1 : im ≤ 1) (hir : 0 < ir) (hir1 : ir ≤ 1) (hb1 : ir ≤ ia) (he0 : ic < 1 + ir - ia)
    (hsum : 2 + ir = ia + ic + if_ + im) (k s u q : (Fin 6 → ℤ) → ℝ) {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hk : scaledNorm L β (ENNReal.ofReal ia⁻¹) k ≤ ENNReal.ofReal A)
    (hs : scaledNorm L β (ENNReal.ofReal ic⁻¹) s ≤ ENNReal.ofReal B)
    (hu : scaledNorm L β (ENNReal.ofReal if_⁻¹) u ≤ ENNReal.ofReal C)
    (hq : scaledNorm L β (ENNReal.ofReal im⁻¹) q ≤ ENNReal.ofReal D) :
    scaledNorm L β (ENNReal.ofReal ir⁻¹) (fun x => ∑' y, k y *
        (corrLength L β ^ 6 * s (x - y) * ∑' z, u z * q (x - y - z))) ≤
      ENNReal.ofReal (A * B * C * D) := by
  have h := chainR L β (a := ia⁻¹) (c := ic⁻¹) (f := if_⁻¹) (m := im⁻¹) (r := ir⁻¹)
    ((one_le_inv₀ hia).2 hia1) ((one_le_inv₀ hic).2 hic1) ((one_le_inv₀ hif).2 hif1)
    ((one_le_inv₀ him).2 him1) ((one_le_inv₀ hir).2 hir1) (by rw [inv_inv, inv_inv]; exact hb1)
    (by rw [inv_inv, inv_inv, inv_inv]; exact he0)
    (by rw [inv_inv, inv_inv, inv_inv, inv_inv, inv_inv]; linarith) k s u q
  refine h.trans ?_
  calc scaledNorm L β (ENNReal.ofReal ia⁻¹) k * (scaledNorm L β (ENNReal.ofReal ic⁻¹) s *
        (scaledNorm L β (ENNReal.ofReal if_⁻¹) u * scaledNorm L β (ENNReal.ofReal im⁻¹) q))
      ≤ ENNReal.ofReal A * (ENNReal.ofReal B * (ENNReal.ofReal C * ENNReal.ofReal D)) := by
        gcongr
    _ = ENNReal.ofReal (A * B * C * D) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hA]
        ring_nf

/-- The two parts of a row test, with one kernel at a gained exponent. -/
theorem triple (L : ℕ) (β : ℝ≥0) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100)
    (k s u q₀ q₁ : (Fin 6 → ℤ) → ℝ) {U G F0 F1 : ℝ} (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hF0 : 0 ≤ F0) (hF1 : 0 ≤ F1)
    (hk : ∀ x : ℝ, 2 / 3 ≤ x → x ≤ 1 → scaledNorm L β (ENNReal.ofReal x⁻¹) k ≤ ENNReal.ofReal U)
    (hs : ∀ x : ℝ, 2 / 3 ≤ x → x ≤ 1 → scaledNorm L β (ENNReal.ofReal x⁻¹) s ≤ ENNReal.ofReal U)
    (hu : ∀ x : ℝ, 2 / 3 ≤ x → x ≤ 1 → scaledNorm L β (ENNReal.ofReal x⁻¹) u ≤ ENNReal.ofReal U)
    (σ : Fin 3)
    (hgk : σ = 0 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) k ≤ ENNReal.ofReal G)
    (hgs : σ = 1 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) s ≤ ENNReal.ofReal G)
    (hgu : σ = 2 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) u ≤ ENNReal.ofReal G)
    (hq0 : scaledNorm L β (ENNReal.ofReal 3) q₀ ≤ ENNReal.ofReal F0)
    (hq1 : scaledNorm L β (ENNReal.ofReal 2) q₁ ≤ ENNReal.ofReal F1) :
    scaledNorm L β (ENNReal.ofReal (2 / 3 - ρ)⁻¹) (fun x => ∑' y, k y *
        (corrLength L β ^ 6 * s (x - y) * ∑' z, u z * q₀ (x - y - z))) +
      scaledNorm L β (ENNReal.ofReal (2 / 3 - ρ)⁻¹) (fun x => ∑' y, k y *
        (corrLength L β ^ 6 * s (x - y) * ∑' z, u z * q₁ (x - y - z))) ≤
      ENNReal.ofReal (U * U * (F0 + F1) * G) := by
  have hq0' : scaledNorm L β (ENNReal.ofReal (3⁻¹ : ℝ)⁻¹) q₀ ≤ ENNReal.ofReal F0 := by
    rwa [inv_inv]
  have hq1' : scaledNorm L β (ENNReal.ofReal (2⁻¹ : ℝ)⁻¹) q₁ ≤ ENNReal.ofReal F1 := by
    rwa [inv_inv]
  have hfin : ∀ a b : ℝ, a = U * U * F0 * G → b = U * U * F1 * G →
      ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (U * U * (F0 + F1) * G) := by
    intro a b ha hb
    rw [ha, hb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  fin_cases σ
  · have g := hgk rfl
    refine (add_le_add
      (chain_inv L β (ia := 1 - 2 * ρ) (ic := 2 / 3) (if_ := 2 / 3 + ρ) (im := 3⁻¹)
        (ir := 2 / 3 - ρ) (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith)
        (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) k s u q₀ hG hU hU (g _ (Or.inl rfl))
        (hs _ (by norm_num) (by norm_num)) (hu _ (by linarith) (by linarith)) hq0')
      (chain_inv L β (ia := 5 / 6 - ρ) (ic := 2 / 3) (if_ := 2 / 3) (im := 2⁻¹)
        (ir := 2 / 3 - ρ) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) k s u q₁ hG hU hU (g _ (Or.inr rfl))
        (hs _ (by norm_num) (by norm_num)) (hu _ (by norm_num) (by norm_num)) hq1')).trans
      (le_of_eq (hfin _ _ (by ring) (by ring)))
  · have g := hgs rfl
    refine (add_le_add
      (chain_inv L β (ia := 2 / 3) (ic := 1 - 2 * ρ) (if_ := 2 / 3 + ρ) (im := 3⁻¹)
        (ir := 2 / 3 - ρ) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) k s u q₀ hU hG hU (hk _ (by norm_num) (by norm_num))
        (g _ (Or.inl rfl)) (hu _ (by linarith) (by linarith)) hq0')
      (chain_inv L β (ia := 2 / 3) (ic := 5 / 6 - ρ) (if_ := 2 / 3) (im := 2⁻¹)
        (ir := 2 / 3 - ρ) (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) k s u q₁ hU hG hU (hk _ (by norm_num) (by norm_num))
        (g _ (Or.inr rfl)) (hu _ (by norm_num) (by norm_num)) hq1')).trans
      (le_of_eq (hfin _ _ (by ring) (by ring)))
  · have g := hgu rfl
    refine (add_le_add
      (chain_inv L β (ia := 2 / 3) (ic := 2 / 3 + ρ) (if_ := 1 - 2 * ρ) (im := 3⁻¹)
        (ir := 2 / 3 - ρ) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) k s u q₀ hU hU hG (hk _ (by norm_num) (by norm_num))
        (hs _ (by linarith) (by linarith)) (g _ (Or.inl rfl)) hq0')
      (chain_inv L β (ia := 2 / 3) (ic := 2 / 3) (if_ := 5 / 6 - ρ) (im := 2⁻¹)
        (ir := 2 / 3 - ρ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
        (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) k s u q₁ hU hU hG (hk _ (by norm_num) (by norm_num))
        (hs _ (by norm_num) (by norm_num)) (g _ (Or.inr rfl)) hq1')).trans
      (le_of_eq (hfin _ _ (by ring) (by ring)))

/-- The kernel table of the three arms. -/
noncomputable def kern (e₀ μ m₂ : (Fin 6 → ℤ) → ℝ) (i : Fin 3) : (Fin 6 → ℤ) → ℝ :=
  if i = 0 then e₀ else if i = 1 then μ else m₂

/-- A quantity below two others is below their geometric interpolation. -/
theorem le_interp {a x y : ℝ≥0∞} (hx : a ≤ x) (hy : a ≤ y) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    a ≤ x ^ (1 - θ) * y ^ θ := by
  calc a = a ^ (1 - θ) * a ^ θ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) h0, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ x ^ (1 - θ) * y ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow hx (by linarith)) (ENNReal.rpow_le_rpow hy h0)

/-- The exponent relations of the exceptional row. -/
theorem err_exponents {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) :
    1 ≤ (2 - ρ) / 2 * (2 / 3 - ρ)⁻¹ ∧
    1 ≤ (3 / 2) / ((1 - ρ) * (2 / (2 - ρ))) ∧
    1 ≤ (1 - 5 * ρ / 6)⁻¹ / (2 / (2 - ρ)) ∧
    1 + ((2 - ρ) / 2 * (2 / 3 - ρ)⁻¹)⁻¹ =
      ((3 / 2) / ((1 - ρ) * (2 / (2 - ρ))))⁻¹ + ((1 - 5 * ρ / 6)⁻¹ / (2 / (2 - ρ)))⁻¹ := by
  have h1 : (2 / 3 - ρ) ≠ 0 := by intro h; linarith
  have h2 : (2 - ρ) ≠ 0 := by intro h; linarith
  have h3 : (1 - ρ) ≠ 0 := by intro h; linarith
  have h4 : (1 - 5 * ρ / 6) ≠ 0 := by intro h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]; linarith
  · rw [one_le_div (mul_pos (by linarith) (div_pos (by norm_num) (by linarith))),
      show (1 - ρ) * (2 / (2 - ρ)) = 2 * (1 - ρ) / (2 - ρ) by ring,
      div_le_iff₀ (by linarith)]
    nlinarith
  · rw [one_le_div (div_pos (by norm_num) (by linarith)), div_le_iff₀ (by linarith),
      inv_mul_eq_div,
      le_div_iff₀ (by linarith)]
    nlinarith
  · field_simp
    ring

/-- Every row of the three-arm test other than the bulk-bulk-bulk row. -/
theorem rows {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β)
    (arm : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (e₀ μ : (Fin 6 → ℤ) → ℝ) (eT : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∀ x, μ x ≤ 1) (hμs : Summable μ) (hμm : ∑' x, μ x ≤ 1)
    (hμev : ∀ x, μ (-x) = μ x) (he0 : ∀ x, 0 ≤ e₀ x) (he2 : ∀ x, e₀ x ≤ 2 * μ x)
    (heev : ∀ x, e₀ (-x) = e₀ x) (heT : ∀ A x y, 0 ≤ eT A x y)
    (harm0 : ∀ A x y, arm 0 A x y ≤ ENNReal.ofReal (e₀ (y - x)))
    (harm1 : ∀ A x y, arm 1 A x y ≤ ENNReal.ofReal (μ (y - x)))
    (harm2 : ∀ A x y, arm 2 A x y ≤ ENNReal.ofReal (μ (y - x)))
    (harm2' : ∀ A x y, arm 2 A x y ≤ ENNReal.ofReal (2 * eT A x y))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100)
    {U G Ke F0 F1 CT : ℝ} (hU : 2 ≤ U) (hG : 0 ≤ G) (hKe : 0 ≤ Ke) (hF0 : 0 ≤ F0)
    (hF1 : 0 ≤ F1) (hCT : 0 ≤ CT)
    (hμU : scaledNorm L β (ENNReal.ofReal (3 / 2)) μ ≤ ENNReal.ofReal (U / 2))
    (hgain0 : ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤ ENNReal.ofReal G)
    (hgain2 : ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) (fun w => min (μ w) (2 * eT ∅ 0 w)) ≤
        ENNReal.ofReal G)
    (hKl2 : ∀ A a, (∑' y, ENNReal.ofReal (2 * eT A a y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal Ke)
    (hKG : (Ke * corrLength L β ^ 3) ^ ρ * U ≤ G)
    (q q₀ q₁ : (Fin 6 → ℤ) → ℝ) (hq₀ : ∀ x, 0 ≤ q₀ x) (hq₁ : ∀ x, 0 ≤ q₁ x)
    (hq : ∀ x, q x = q₀ x + q₁ x) (hq1 : ∀ x, q x ≤ 1)
    (hq0n : scaledNorm L β 3 q₀ ≤ ENNReal.ofReal F0)
    (hq1n : scaledNorm L β 2 q₁ ≤ ENNReal.ofReal F1)
    (Fφ : ℝ≥0∞)
    (htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) * Fφ *
          scaledNorm L β (ENNReal.ofReal (2 / 3 - ρ)⁻¹) (fun x => (g' x).toReal))
    (t i j : Fin 3) (htij : ¬(t = 1 ∧ i = 1 ∧ j = 1)) :
    (∫⁻ p, (sourceRowRate L β (arm t) (fun x => ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm j ∅ 0 (z - w)) *
          ENNReal.ofReal (q (x - z))) p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1 / 100 : ℝ) ≤
      ENNReal.ofReal CT * Fφ * ENNReal.ofReal (U * U * (F0 + F1) * G) := by
  set ξ := corrLength L β with hξdef
  set m₂ : (Fin 6 → ℤ) → ℝ := fun w => min (μ w) (2 * eT ∅ 0 w) with hm₂
  set kk := kern e₀ μ m₂ with hkkdef
  have hk0 : kk 0 = e₀ := by simp [hkkdef, kern]
  have hk1 : kk 1 = μ := by simp [hkkdef, kern]
  have hk2 : kk 2 = m₂ := by simp [hkkdef, kern]
  have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hm0 : ∀ w, 0 ≤ m₂ w := fun w => le_min (hμ0 w) (by linarith [heT ∅ 0 w])
  have hmμ : ∀ w, m₂ w ≤ μ w := fun w => min_le_left _ _
  have hes : Summable e₀ := Summable.of_nonneg_of_le he0 he2 (hμs.mul_left 2)
  have hms : Summable m₂ := Summable.of_nonneg_of_le hm0 hmμ hμs
  have hem : ∑' x, e₀ x ≤ 2 :=
    (Summable.tsum_le_tsum he2 hes (hμs.mul_left 2)).trans (by rw [tsum_mul_left]; linarith)
  have hmm : ∑' x, m₂ x ≤ 1 := (Summable.tsum_le_tsum hmμ hms hμs).trans hμm
  have hkk0 : ∀ i x, 0 ≤ kk i x := by
    intro i x; rcases hcases i with rfl | rfl | rfl
    · rw [hk0]; exact he0 x
    · rw [hk1]; exact hμ0 x
    · rw [hk2]; exact hm0 x
  have hkk2 : ∀ i x, kk i x ≤ 2 := by
    intro i x; rcases hcases i with rfl | rfl | rfl
    · rw [hk0]; linarith [he2 x, hμ1 x]
    · rw [hk1]; linarith [hμ1 x]
    · rw [hk2]; linarith [hmμ x, hμ1 x]
  have hkks : ∀ i, Summable (kk i) := by
    intro i; rcases hcases i with rfl | rfl | rfl
    · rw [hk0]; exact hes
    · rw [hk1]; exact hμs
    · rw [hk2]; exact hms
  have hkkm : ∀ i, ∑' x, kk i x ≤ 2 := by
    intro i; rcases hcases i with rfl | rfl | rfl
    · rw [hk0]; exact hem
    · rw [hk1]; linarith
    · rw [hk2]; linarith
  have harmkk : ∀ i w, arm i ∅ 0 w ≤ ENNReal.ofReal (kk i w) := by
    intro i w; rcases hcases i with rfl | rfl | rfl
    · rw [hk0]; simpa using harm0 ∅ 0 w
    · rw [hk1]; simpa using harm1 ∅ 0 w
    · rw [hk2]
      change arm 2 ∅ 0 w ≤ ENNReal.ofReal (min (μ w) (2 * eT ∅ 0 w))
      rw [ENNReal.ofReal_mono.map_min]
      exact le_min (by simpa using harm2 ∅ 0 w) (by simpa using harm2' ∅ 0 w)
  have hU0 : 0 ≤ U := by linarith
  have hgoodk : ∀ i, ∀ x : ℝ, 2 / 3 ≤ x → x ≤ 1 →
      scaledNorm L β (ENNReal.ofReal x⁻¹) (kk i) ≤ ENNReal.ofReal U := by
    intro i; rcases hcases i with rfl | rfl | rfl
    · rw [hk0]
      refine good_of L β he0 hes hU0 (hem.trans hU) ?_
      calc scaledNorm L β (ENNReal.ofReal (3 / 2)) e₀
          ≤ scaledNorm L β (ENNReal.ofReal (3 / 2)) (fun x => 2 * μ x) := sn_mono' L β _ he0 he2
        _ = ENNReal.ofReal 2 * scaledNorm L β (ENNReal.ofReal (3 / 2)) μ :=
          sn_const_mul L β _ (by norm_num) μ
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (U / 2) := mul_le_mul' le_rfl hμU
        _ = ENNReal.ofReal U := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    · rw [hk1]
      exact good_of L β hμ0 hμs hU0 (hμm.trans (by linarith))
        (hμU.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    · rw [hk2]
      exact good_of L β hm0 hms hU0 (hmm.trans (by linarith))
        ((sn_mono' L β _ hm0 hmμ).trans (hμU.trans (ENNReal.ofReal_le_ofReal (by linarith))))
  have hone : ∀ x : ℝ, 0 < x → x ≤ 1 → (1 : ℝ≥0∞) ≤ ENNReal.ofReal x⁻¹ := fun x h0 h1 =>
    ENNReal.one_le_ofReal.2 ((one_le_inv₀ h0).2 h1)
  have hgoodS : ∀ i, ∀ x : ℝ, 2 / 3 ≤ x → x ≤ 1 →
      scaledNorm L β (ENNReal.ofReal x⁻¹) (smJ L (kk i)) ≤ ENNReal.ofReal U :=
    fun i x h1 h2 => by
      rw [smJ_def]
      exact (Auxiliary2526.conv_scaled_le hL β (hone x (by linarith) h2) (kk i)
        (hkk0 i)).trans (hgoodk i x h1 h2)
  have hgaink : ∀ i, i ≠ 1 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) (kk i) ≤ ENNReal.ofReal G := by
    intro i hi x hx; rcases hcases i with rfl | rfl | rfl
    · rw [hk0]; exact hgain0 x hx
    · exact absurd rfl hi
    · rw [hk2]; exact hgain2 x hx
  have hgainS : ∀ i, i ≠ 1 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) (smJ L (kk i)) ≤ ENNReal.ofReal G := by
    intro i hi x hx
    have hx0 : 0 < x := by rcases hx with rfl | rfl <;> linarith
    have hx1 : x ≤ 1 := by rcases hx with rfl | rfl <;> linarith
    rw [smJ_def]
    exact (Auxiliary2526.conv_scaled_le hL β (hone x hx0 hx1) (kk i) (hkk0 i)).trans (hgaink i hi x hx)
  -- the product majorant
  obtain ⟨hsi0, hsi2, hsis, -⟩ := smJ_facts hL (hkk0 i) (hkk2 i) (hkks i) (hkkm i)
  obtain ⟨hsj0, -, hsjs, hsjm⟩ := smJ_facts hL (hkk0 j) (hkk2 j) (hkks j) (hkkm j)
  have hqq0 : ∀ x, q₀ x ≤ 1 := fun x => by linarith [hq x, hq1 x, hq₁ x]
  have hqq1 : ∀ x, q₁ x ≤ 1 := fun x => by linarith [hq x, hq1 x, hq₀ x]
  have hinner : ∀ (qm : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ qm x) → (∀ x, qm x ≤ 1) → ∀ x,
      0 ≤ ∑' z, smJ L (kk j) z * qm (x - z) ∧ ∑' z, smJ L (kk j) z * qm (x - z) ≤ 2 := by
    intro qm h0 h1 x
    refine ⟨tsum_nonneg fun z => mul_nonneg (hsj0 z) (h0 _), ?_⟩
    calc ∑' z, smJ L (kk j) z * qm (x - z) ≤ ∑' z, smJ L (kk j) z :=
          Summable.tsum_le_tsum (fun z => mul_le_of_le_one_right (hsj0 z) (h1 _))
            (summable_mul_bdd hsj0 hsjs h0 h1 x) hsjs
      _ ≤ 2 := hsjm
  set g₀ : (Fin 6 → ℤ) → ℝ := fun x => ξ ^ 6 * smJ L (kk i) x *
    ∑' z, smJ L (kk j) z * q₀ (x - z) with hg₀
  set g₁ : (Fin 6 → ℤ) → ℝ := fun x => ξ ^ 6 * smJ L (kk i) x *
    ∑' z, smJ L (kk j) z * q₁ (x - z) with hg₁
  have hξ6 : 0 ≤ ξ ^ 6 := by positivity
  have hg0 : ∀ (qm : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ qm x) → (∀ x, qm x ≤ 1) →
      (∀ x, 0 ≤ ξ ^ 6 * smJ L (kk i) x * ∑' z, smJ L (kk j) z * qm (x - z)) ∧
      (∀ x, ξ ^ 6 * smJ L (kk i) x * ∑' z, smJ L (kk j) z * qm (x - z) ≤ ξ ^ 6 * 2 * 2) ∧
      Summable (fun x => ξ ^ 6 * smJ L (kk i) x * ∑' z, smJ L (kk j) z * qm (x - z)) := by
    intro qm h0 h1
    refine ⟨fun x => mul_nonneg (mul_nonneg hξ6 (hsi0 x)) (hinner qm h0 h1 x).1,
      fun x => ?_, ?_⟩
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hsi2 x) hξ6) (hinner qm h0 h1 x).2
        (hinner qm h0 h1 x).1 (by positivity)
    · refine Summable.of_nonneg_of_le
        (fun x => mul_nonneg (mul_nonneg hξ6 (hsi0 x)) (hinner qm h0 h1 x).1)
        (fun x => mul_le_mul_of_nonneg_left (hinner qm h0 h1 x).2
          (mul_nonneg hξ6 (hsi0 x))) ((hsis.mul_left (ξ ^ 6)).mul_right 2)
  obtain ⟨hg₀0, hg₀B, hg₀s⟩ := hg0 q₀ hq₀ hqq0
  obtain ⟨hg₁0, hg₁B, hg₁s⟩ := hg0 q₁ hq₁ hqq1
  have hΦ : ∀ x, ENNReal.ofReal (corrLength L β ^ 6) *
      (∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z)) *
      ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm j ∅ 0 (z - w)) *
        ENNReal.ofReal (q (x - z)) ≤ ENNReal.ofReal (g₀ x + g₁ x) := fun x =>
    phi_major hL (arm i ∅ 0) (arm j ∅ 0) (hkk0 i) (hkk0 j) (hkk2 i) (hkk2 j) (hkks i) (hkks j)
      (harmkk i) (harmkk j) q q₀ q₁ hq₀ hq₁ hq hq1 hξ6 x
  have hq0n' : scaledNorm L β (ENNReal.ofReal 3) q₀ ≤ ENNReal.ofReal F0 := by
    rwa [ENNReal.ofReal_ofNat]
  have hq1n' : scaledNorm L β (ENNReal.ofReal 2) q₁ ≤ ENNReal.ofReal F1 := by
    rwa [ENNReal.ofReal_ofNat]
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / 3 - ρ)⁻¹ := hone _ (by linarith) (by linarith)
  by_cases ht2 : t = 2
  · subst ht2
    obtain ⟨e1, e2, e3, e4⟩ := err_exponents hρ0 hρ1
    have hθ1 : ρ < 1 := by linarith
    have hK : ∀ A a, (∑' y, ENNReal.ofReal (2 * eT A a y) ^ (2 : ℝ)) ^ (ρ / 2) ≤
        ENNReal.ofReal Ke ^ ρ := by
      intro A a
      calc (∑' y, ENNReal.ofReal (2 * eT A a y) ^ (2 : ℝ)) ^ (ρ / 2)
          = ((∑' y, ENNReal.ofReal (2 * eT A a y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ ρ := by
            rw [← ENNReal.rpow_mul]; congr 1; ring
        _ ≤ ENNReal.ofReal Ke ^ ρ := ENNReal.rpow_le_rpow (hKl2 A a) hρ0.le
    have hρarm : ∀ A x y, arm 2 A x y ≤
        ENNReal.ofReal (μ (y - x)) ^ (1 - ρ) * ENNReal.ofReal (2 * eT A x y) ^ ρ :=
      fun A x y => le_interp (harm2 A x y) (harm2' A x y) hρ0.le hθ1.le
    have hsz := err_size_le hL hβ hξ (arm 2) μ hμ0 hμ1 hμev (fun A x y => 2 * eT A x y)
      hρ0 hθ1 (ENNReal.rpow_ne_top_of_nonneg hρ0.le ENNReal.ofReal_ne_top) hK hρarm _
      (fun x => g₀ x + g₁ x) (fun x => add_nonneg (hg₀0 x) (hg₁0 x)) (hg₀s.add hg₁s)
      (B := ξ ^ 6 * 2 * 2 + ξ ^ 6 * 2 * 2) (fun x => add_le_add (hg₀B x) (hg₁B x)) hΦ Fφ
      (r := (2 / 3 - ρ)⁻¹) (pm := 3 / 2) (pg := (1 - 5 * ρ / 6)⁻¹) (by
        have : 0 < 2 / 3 - ρ := by linarith
        positivity) (by norm_num) (by
        have : 0 < 1 - 5 * ρ / 6 := by linarith
        positivity) e1 e2 e3 e4 htree
    refine hsz.trans ?_
    have hpg1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - 5 * ρ / 6)⁻¹ := hone _ (by linarith) (by linarith)
    have hg₀n : scaledNorm L β (ENNReal.ofReal (1 - 5 * ρ / 6)⁻¹) g₀ ≤
        ENNReal.ofReal (U * U * F0) := by
      have h := chain0 L β (c := (2 / 3)⁻¹) (f := (1 - 5 * ρ / 6)⁻¹) (m := 3)
        (r := (1 - 5 * ρ / 6)⁻¹) (by norm_num) ((one_le_inv₀ (by linarith)).2 (by linarith))
        (by norm_num) ((one_le_inv₀ (by linarith)).2 (by linarith))
        (by rw [inv_inv, inv_inv]; linarith) (by rw [inv_inv, inv_inv]; ring)
        (smJ L (kk i)) (smJ L (kk j)) q₀
      refine h.trans ?_
      calc scaledNorm L β (ENNReal.ofReal (2 / 3)⁻¹) (smJ L (kk i)) *
            (scaledNorm L β (ENNReal.ofReal (1 - 5 * ρ / 6)⁻¹) (smJ L (kk j)) *
              scaledNorm L β (ENNReal.ofReal 3) q₀)
          ≤ ENNReal.ofReal U * (ENNReal.ofReal U * ENNReal.ofReal F0) := by
            gcongr
            · exact hgoodS i _ le_rfl (by norm_num)
            · exact hgoodS j _ (by linarith) (by linarith)
        _ = ENNReal.ofReal (U * U * F0) := by
            rw [← ENNReal.ofReal_mul hU0, ← ENNReal.ofReal_mul hU0, ← mul_assoc]
    have hg₁n : scaledNorm L β (ENNReal.ofReal (1 - 5 * ρ / 6)⁻¹) g₁ ≤
        ENNReal.ofReal (U * U * F1) := by
      have h := chain0 L β (c := (2 / 3)⁻¹) (f := (5 / 6 - 5 * ρ / 6)⁻¹) (m := 2)
        (r := (1 - 5 * ρ / 6)⁻¹) (by norm_num) ((one_le_inv₀ (by linarith)).2 (by linarith))
        (by norm_num) ((one_le_inv₀ (by linarith)).2 (by linarith))
        (by rw [inv_inv, inv_inv]; linarith) (by rw [inv_inv, inv_inv, inv_inv]; ring)
        (smJ L (kk i)) (smJ L (kk j)) q₁
      refine h.trans ?_
      calc scaledNorm L β (ENNReal.ofReal (2 / 3)⁻¹) (smJ L (kk i)) *
            (scaledNorm L β (ENNReal.ofReal (5 / 6 - 5 * ρ / 6)⁻¹) (smJ L (kk j)) *
              scaledNorm L β (ENNReal.ofReal 2) q₁)
          ≤ ENNReal.ofReal U * (ENNReal.ofReal U * ENNReal.ofReal F1) := by
            gcongr
            · exact hgoodS i _ le_rfl (by norm_num)
            · exact hgoodS j _ (by linarith) (by linarith)
        _ = ENNReal.ofReal (U * U * F1) := by
            rw [← ENNReal.ofReal_mul hU0, ← ENNReal.ofReal_mul hU0, ← mul_assoc]
    have hgn : scaledNorm L β (ENNReal.ofReal (1 - 5 * ρ / 6)⁻¹) (fun x => g₀ x + g₁ x) ≤
        ENNReal.ofReal (U * U * (F0 + F1)) := by
      refine (sn_add_le L β hpg1 g₀ g₁).trans ((add_le_add hg₀n hg₁n).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hμn : scaledNorm L β (ENNReal.ofReal (3 / 2)) μ ^ (1 - ρ) ≤ ENNReal.ofReal U := by
      calc scaledNorm L β (ENNReal.ofReal (3 / 2)) μ ^ (1 - ρ)
          ≤ ENNReal.ofReal U ^ (1 - ρ) :=
            ENNReal.rpow_le_rpow (hμU.trans (ENNReal.ofReal_le_ofReal (by linarith)))
              (by linarith)
        _ = ENNReal.ofReal (U ^ (1 - ρ)) := ENNReal.ofReal_rpow_of_nonneg hU0 (by linarith)
        _ ≤ ENNReal.ofReal U := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc U ^ (1 - ρ) ≤ U ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = U := Real.rpow_one U
    have hKξ : ENNReal.ofReal Ke ^ ρ * ENNReal.ofReal (ξ ^ (3 * ρ)) =
        ENNReal.ofReal ((Ke * ξ ^ 3) ^ ρ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hKe hρ0.le, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow hKe (by positivity), ← Real.rpow_natCast ξ 3, ← Real.rpow_mul hξ.le]
      norm_num
    calc ENNReal.ofReal CT * Fφ * ENNReal.ofReal Ke ^ ρ * (ENNReal.ofReal (ξ ^ (3 * ρ)) *
          scaledNorm L β (ENNReal.ofReal (3 / 2)) μ ^ (1 - ρ) *
            scaledNorm L β (ENNReal.ofReal (1 - 5 * ρ / 6)⁻¹) (fun x => g₀ x + g₁ x))
        = ENNReal.ofReal CT * Fφ * ((ENNReal.ofReal Ke ^ ρ * ENNReal.ofReal (ξ ^ (3 * ρ))) *
          scaledNorm L β (ENNReal.ofReal (3 / 2)) μ ^ (1 - ρ) *
            scaledNorm L β (ENNReal.ofReal (1 - 5 * ρ / 6)⁻¹) (fun x => g₀ x + g₁ x)) := by
          ring
      _ ≤ ENNReal.ofReal CT * Fφ * (ENNReal.ofReal ((Ke * ξ ^ 3) ^ ρ) * ENNReal.ofReal U *
          ENNReal.ofReal (U * U * (F0 + F1))) := by
          rw [hKξ]; gcongr
      _ = ENNReal.ofReal CT * Fφ * ENNReal.ofReal ((Ke * ξ ^ 3) ^ ρ * U * (U * U * (F0 + F1))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal CT * Fφ * ENNReal.ofReal (U * U * (F0 + F1) * G) := by
          refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
          calc (Ke * ξ ^ 3) ^ ρ * U * (U * U * (F0 + F1))
              = ((Ke * ξ ^ 3) ^ ρ * U) * (U * U * (F0 + F1)) := by ring
            _ ≤ G * (U * U * (F0 + F1)) := mul_le_mul_of_nonneg_right hKG (by positivity)
            _ = U * U * (F0 + F1) * G := by ring
  · have hkt : ∀ A x y, arm t A x y ≤ ENNReal.ofReal (kk t (y - x)) := by
      rcases hcases t with rfl | rfl | rfl
      · rw [hk0]; exact harm0
      · rw [hk1]; exact harm1
      · exact absurd rfl ht2
    have hktev : ∀ x, kk t (-x) = kk t x := by
      rcases hcases t with rfl | rfl | rfl
      · rw [hk0]; exact heev
      · rw [hk1]; exact hμev
      · exact absurd rfl ht2
    have hs := size_le hL hβ (arm t) (kk t) (hkk0 t) hktev (hkks t) hkt _ g₀ g₁ hg₀0 hg₁0
      hg₀B hg₁B hΦ hCT Fφ hr1 htree
    refine hs.trans ?_
    gcongr
    have key : ∃ σ : Fin 3,
        (σ = 0 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
          scaledNorm L β (ENNReal.ofReal x⁻¹) (kk t) ≤ ENNReal.ofReal G) ∧
        (σ = 1 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
          scaledNorm L β (ENNReal.ofReal x⁻¹) (smJ L (kk i)) ≤ ENNReal.ofReal G) ∧
        (σ = 2 → ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
          scaledNorm L β (ENNReal.ofReal x⁻¹) (smJ L (kk j)) ≤ ENNReal.ofReal G) := by
      by_cases h0 : t = 0
      · exact ⟨0, fun _ => hgaink t (by rw [h0]; decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
      · have ht1 : t = 1 := ((hcases t).resolve_left h0).resolve_right ht2
        by_cases hi : i = 1
        · have hj : j ≠ 1 := fun hj => htij ⟨ht1, hi, hj⟩
          exact ⟨2, fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun _ => hgainS j hj⟩
        · exact ⟨1, fun h => absurd h (by decide), fun _ => hgainS i hi,
            fun h => absurd h (by decide)⟩
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := key
    exact triple L β hρ0 hρ1 (kk t) (smJ L (kk i)) (smJ L (kk j)) q₀ q₁ hU0 hG hF0 hF1
      (hgoodk t) (hgoodS i) (hgoodS j) σ hσ0 hσ1 hσ2 hq0n' hq1n'

end Auxiliary2630

end Z6
