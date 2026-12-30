module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
import Z6.External.YoungConvolution

/-!
# Fourier tree estimate

With `q₀' = q₀/(q₀-1)` and `r = q₀/(q₀-2)`, Hölder (`1/q₀' = 1/q₀ + 1/r`) and Young (`2/q₀' = 1 +
1/r`) give `‖E (b₁ * b₂)‖_(q₀') ≤ ‖E‖_(q₀) ‖b₁‖_(q₀') ‖b₂‖_(q₀')`, and induction on the tree gives
the branch bound. Along the spine of the tree with a free leaf the `L¹` norm is tracked: Hölder
(`1 = 1/q₀ + 1/q₀'`) and Young (`L¹ * L^(q₀') ⊆ L^(q₀')`) give `‖E (p * b)‖_1 ≤ ‖E‖_(q₀) ‖p‖_1
‖b‖_(q₀')`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary25

variable {ι : Type*}

theorem branchTransform_of (E : UnitAddTorus (Fin 6) → ℝ) (F : ι → UnitAddTorus (Fin 6) → ℝ)
    (i : ι) : branchTransform E F (FreeMagma.of i) = E * F i := rfl

theorem branchTransform_mul (E : UnitAddTorus (Fin 6) → ℝ) (F : ι → UnitAddTorus (Fin 6) → ℝ)
    (x y : FreeMagma ι) :
    branchTransform E F (x * y) =
      E * convolution (branchTransform E F x) (branchTransform E F y)
        (ContinuousLinearMap.mul ℝ ℝ) volume := rfl

theorem aestronglyMeasurable_branchTransform {E : UnitAddTorus (Fin 6) → ℝ}
    {F : ι → UnitAddTorus (Fin 6) → ℝ} (hEm : AEStronglyMeasurable E volume)
    (hFm : ∀ i, AEStronglyMeasurable (F i) volume) (T : FreeMagma ι) :
    AEStronglyMeasurable (branchTransform E F T) volume := by
  induction T using FreeMagma.recOnMul with
  | ih1 i => exact hEm.mul (hFm i)
  | ih2 x y hx hy => exact hEm.mul (hx.convolution _ hy)

/-- Young's inequality for the real convolution on the torus. -/
theorem eLpNorm_convolution_mul_le {f g : UnitAddTorus (Fin 6) → ℝ} {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (h : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) q volume ≤
      eLpNorm f p volume * eLpNorm g r volume := by
  have := eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.mul ℝ ℝ) hp hr h hf hg
  simpa [ContinuousLinearMap.opENorm_mul] using this

/-- Hölder's inequality for a real product on the torus. -/
theorem eLpNorm_mul_le_of_holderTriple {f g : UnitAddTorus (Fin 6) → ℝ} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (f * g) r volume ≤ eLpNorm f p volume * eLpNorm g q volume :=
  eLpNorm_smul_le_mul_eLpNorm hf hg

theorem ofReal_inv {x : ℝ} (hx : 0 < x) : (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal x⁻¹ :=
  (ENNReal.ofReal_inv_of_pos hx).symm

section Exponents

variable {q₀ : ℝ} (hq₀ : 2 < q₀)
include hq₀

theorem one_le_conj : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q₀ / (q₀ - 1)) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_div (by linarith)).2 (by linarith))

theorem holderTriple_mid :
    ENNReal.HolderTriple (ENNReal.ofReal q₀) (ENNReal.ofReal (q₀ / (q₀ - 2)))
      (ENNReal.ofReal (q₀ / (q₀ - 1))) := by
  have h1 : q₀ - 1 ≠ 0 := by linarith
  have h2 : q₀ - 2 ≠ 0 := by linarith
  have h0 : q₀ ≠ 0 := by linarith
  constructor
  rw [ofReal_inv (by linarith), ofReal_inv (div_pos (by linarith) (by linarith)),
    ofReal_inv (div_pos (by linarith) (by linarith)), ← ENNReal.ofReal_add (by positivity)
      (inv_nonneg.2 (div_nonneg (by linarith) (by linarith)))]
  congr 1
  field_simp
  ring

theorem holderConjugate_conj :
    ENNReal.HolderTriple (ENNReal.ofReal q₀) (ENNReal.ofReal (q₀ / (q₀ - 1))) 1 := by
  have h1 : q₀ - 1 ≠ 0 := by linarith
  have h0 : q₀ ≠ 0 := by linarith
  constructor
  rw [ofReal_inv (by linarith), ofReal_inv (div_pos (by linarith) (by linarith)),
    ← ENNReal.ofReal_add (by positivity)
      (inv_nonneg.2 (div_nonneg (by linarith) (by linarith))), inv_one, ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

theorem young_exponents :
    (ENNReal.ofReal (q₀ / (q₀ - 1)))⁻¹ + (ENNReal.ofReal (q₀ / (q₀ - 1)))⁻¹ =
      1 + (ENNReal.ofReal (q₀ / (q₀ - 2)))⁻¹ := by
  have h1 : q₀ - 1 ≠ 0 := by linarith
  have h2 : q₀ - 2 ≠ 0 := by linarith
  have h0 : q₀ ≠ 0 := by linarith
  rw [ofReal_inv (div_pos (by linarith) (by linarith)),
    ofReal_inv (div_pos (by linarith) (by linarith)), ← ENNReal.ofReal_add
      (inv_nonneg.2 (div_nonneg (by linarith) (by linarith)))
      (inv_nonneg.2 (div_nonneg (by linarith) (by linarith))), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (inv_nonneg.2 (div_nonneg (by linarith) (by linarith)))]
  congr 1
  field_simp
  ring

end Exponents

section Bounds

variable {q₀ : ℝ} (hq₀ : 2 < q₀) {E : UnitAddTorus (Fin 6) → ℝ}
  (hEm : AEStronglyMeasurable E volume) {F : ι → UnitAddTorus (Fin 6) → ℝ}
  (hFm : ∀ i, AEStronglyMeasurable (F i) volume)
include hq₀ hEm hFm

/-- The branch bound, by induction on the tree. -/
theorem eLpNorm_branchTransform_le (T : FreeMagma ι) :
    eLpNorm (branchTransform E F T) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume ≤
      eLpNorm E (ENNReal.ofReal q₀) volume ^ (T.length - 1) *
        FreeMagma.lift (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) T := by
  have := holderTriple_mid hq₀
  induction T using FreeMagma.recOnMul with
  | ih1 i => simp [branchTransform_of]
  | ih2 x y hx hy =>
    rw [branchTransform_mul, map_mul]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt x.length_pos
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt y.length_pos
    have hlen : (x * y).length - 1 = 1 + a + b := by
      simp only [FreeMagma.length, ha, hb]; omega
    rw [hlen]
    simp only [ha, hb, zero_add, Nat.add_sub_cancel] at hx hy
    calc _ ≤ eLpNorm E (ENNReal.ofReal q₀) volume *
          eLpNorm (convolution (branchTransform E F x) (branchTransform E F y)
            (ContinuousLinearMap.mul ℝ ℝ) volume) (ENNReal.ofReal (q₀ / (q₀ - 2))) volume :=
          eLpNorm_mul_le_of_holderTriple hEm
            ((aestronglyMeasurable_branchTransform hEm hFm x).convolution _
              (aestronglyMeasurable_branchTransform hEm hFm y))
      _ ≤ eLpNorm E (ENNReal.ofReal q₀) volume *
          (eLpNorm (branchTransform E F x) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume *
            eLpNorm (branchTransform E F y) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) := by
          gcongr
          exact eLpNorm_convolution_mul_le (one_le_conj hq₀) (one_le_conj hq₀)
            (young_exponents hq₀) (aestronglyMeasurable_branchTransform hEm hFm x)
            (aestronglyMeasurable_branchTransform hEm hFm y)
      _ ≤ _ := by
          grw [hx, hy]
          apply le_of_eq
          ring

/-- The spine bound: the `L¹` norm along the path from the free leaf to the root. -/
theorem eLpNorm_spine_le (xs : List (FreeMagma ι)) :
    ∀ (P : UnitAddTorus (Fin 6) → ℝ) (B : ℝ≥0∞), AEStronglyMeasurable P volume →
      eLpNorm P 1 volume ≤ B →
      eLpNorm (xs.foldl
          (fun p x => E * convolution p (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ)
            volume) P) 1 volume ≤
        B * (xs.map fun x =>
            eLpNorm E (ENNReal.ofReal q₀) volume ^ x.length *
              FreeMagma.lift
                (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) x).prod := by
  have := holderConjugate_conj hq₀
  induction xs with
  | nil => intro P B _ hPB; simpa using hPB
  | cons x xs ih =>
    intro P B hP hPB
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    refine ih _ _ (hEm.mul (hP.convolution _ (aestronglyMeasurable_branchTransform hEm hFm x))) ?_
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt x.length_pos
    have hx := eLpNorm_branchTransform_le hq₀ hEm hFm x
    rw [ha, zero_add, Nat.add_sub_cancel] at hx
    rw [ha, zero_add]
    calc _ ≤ eLpNorm E (ENNReal.ofReal q₀) volume *
          eLpNorm (convolution P (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ) volume)
            (ENNReal.ofReal (q₀ / (q₀ - 1))) volume :=
          eLpNorm_mul_le_of_holderTriple hEm
            (hP.convolution _ (aestronglyMeasurable_branchTransform hEm hFm x))
      _ ≤ eLpNorm E (ENNReal.ofReal q₀) volume *
          (eLpNorm P 1 volume *
            eLpNorm (branchTransform E F x) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) := by
          gcongr
          exact eLpNorm_convolution_mul_le le_rfl (one_le_conj hq₀) (by simp) hP
            (aestronglyMeasurable_branchTransform hEm hFm x)
      _ ≤ _ := by
          grw [hPB, hx]
          apply le_of_eq
          ring

end Bounds

end Auxiliary25

/-- **Fourier tree estimate.** On the torus with its Haar probability measure, let `2 < q₀ ≤ 4`, `q₀'
= q₀/(q₀-1)`, `E ≥ 0` an edge function and `F_i ≥ 0` leaf factors. For a binary tree `T` with `n`
leaves (leaf `i` carrying `F_i`) the branch transform `b = E(b₁ * b₂)` satisfies `‖b‖_(q₀') ≤
‖E‖_(q₀)^(n-1) ∏ᵢ ‖E F_i‖_(q₀')`. With an additional free leaf of momentum zero, its integral is
at most `E(0) ∏ᵢ ‖E‖_(q₀) ‖E F_i‖_(q₀')`. The tree with the free leaf is encoded by the path from
the free leaf to the root: `x₁` is the branch attached at the lowest branch point (transform `E ·
E(0) · b(x₁)`, the free leaf contributing `E(0)` at momentum zero) and `xs` the branches attached
further up, each step `p ↦ E (p * b(x))`; the integral is that of the root transform. -/
theorem fourier_tree_estimate {ι : Type*} {q₀ : ℝ} (hq₀ : 2 < q₀) (hq₀' : q₀ ≤ 4)
    (E : UnitAddTorus (Fin 6) → ℝ) (hE : ∀ k, 0 ≤ E k) (hEm : AEStronglyMeasurable E volume)
    (F : ι → UnitAddTorus (Fin 6) → ℝ) (hF : ∀ i k, 0 ≤ F i k)
    (hFm : ∀ i, AEStronglyMeasurable (F i) volume) :
    (∀ T : FreeMagma ι,
      eLpNorm (branchTransform E F T) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume ≤
        eLpNorm E (ENNReal.ofReal q₀) volume ^ (T.length - 1) *
          FreeMagma.lift (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume)
            T) ∧
    (∀ (x₁ : FreeMagma ι) (xs : List (FreeMagma ι)),
      ∫⁻ k, ENNReal.ofReal
          (xs.foldl
            (fun p x => E * convolution p (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ)
              volume)
            (fun k => E 0 * E k * branchTransform E F x₁ k) k) ≤
        ENNReal.ofReal (E 0) *
          ((x₁ :: xs).map fun x =>
            eLpNorm E (ENNReal.ofReal q₀) volume ^ x.length *
              FreeMagma.lift
                (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) x).prod) := by
  -- `q₀ ≤ 4` and `F ≥ 0` are not needed for these bounds
  have _ := hq₀'
  have _ := hF
  refine ⟨Auxiliary25.eLpNorm_branchTransform_le hq₀ hEm hFm, fun x₁ xs => ?_⟩
  have hx₁m := Auxiliary25.aestronglyMeasurable_branchTransform hEm hFm x₁
  have hP : (fun k => E 0 * E k * branchTransform E F x₁ k) =
      E 0 • (E * branchTransform E F x₁) := by
    funext k; simp [mul_assoc]
  have hPm : AEStronglyMeasurable (fun k => E 0 * E k * branchTransform E F x₁ k) volume := by
    rw [hP]; exact (hEm.mul hx₁m).const_smul _
  have hPB : eLpNorm (fun k => E 0 * E k * branchTransform E F x₁ k) 1 volume ≤
      ENNReal.ofReal (E 0) * (eLpNorm E (ENNReal.ofReal q₀) volume ^ x₁.length *
        FreeMagma.lift
          (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) x₁) := by
    have := Auxiliary25.holderConjugate_conj hq₀
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt x₁.length_pos
    have hx := Auxiliary25.eLpNorm_branchTransform_le hq₀ hEm hFm x₁
    rw [ha, zero_add, Nat.add_sub_cancel] at hx
    rw [hP, ha, zero_add]
    calc _ ≤ ‖E 0‖ₑ * eLpNorm (E * branchTransform E F x₁) 1 volume := eLpNorm_const_smul_le
      _ ≤ ENNReal.ofReal (E 0) * (eLpNorm E (ENNReal.ofReal q₀) volume *
          eLpNorm (branchTransform E F x₁) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) := by
          rw [Real.eNorm_eq_ofReal (hE 0)]
          gcongr
          exact Auxiliary25.eLpNorm_mul_le_of_holderTriple hEm hx₁m
      _ ≤ _ := by
          grw [hx]
          apply le_of_eq
          ring
  have key := Auxiliary25.eLpNorm_spine_le hq₀ hEm hFm xs _ _ hPm hPB
  rw [List.map_cons, List.prod_cons, ← mul_assoc]
  refine le_trans ?_ key
  have hfold : ∀ (ys : List (FreeMagma ι)) (P : UnitAddTorus (Fin 6) → ℝ),
      AEStronglyMeasurable P volume → AEStronglyMeasurable (ys.foldl
        (fun p x => E * convolution p (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ)
          volume) P) volume := by
    intro ys
    induction ys with
    | nil => intro P hP; exact hP
    | cons y ys ih =>
      intro P hP
      exact ih _ (hEm.mul (hP.convolution _ (Auxiliary25.aestronglyMeasurable_branchTransform hEm hFm y)))
  rw [eLpNorm_one_eq_lintegral_eNorm (hfold xs _ hPm)]
  exact lintegral_mono fun k => Real.ofReal_le_eNorm _

end Z6
