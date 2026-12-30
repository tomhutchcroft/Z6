module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux2
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux4
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux5
import Z6.Proofs.CommonBoundaryBulkArmNormsAux
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
import Z6.Bridge.Law

/-!
# The `L^100` sizes of the rows of the three-arm test

Each row is restored to a tested sum and bounded by the rooted tree norm at the exponent `r` with
`1/r = 2/3 - ρ`. For the entry and bulk arms the test is a convolution of the arm majorant with
the product majorant of `Φ_ij`; the Young and Hölder chain puts one kernel at a gained exponent
and the others at exponents in `[1, 3/2]`. For the exceptional arm the row is interpolated between
the bulk majorant and the exceptional error with power `ρ`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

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

end Auxiliary2568

end Z6
