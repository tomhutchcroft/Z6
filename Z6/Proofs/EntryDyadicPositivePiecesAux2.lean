module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux

/-! # Real convolution powers and the calculus steps -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary523

/-- Real convolution powers. -/
noncomputable def cpR (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
  | 0 => fun z => if z = 0 then 1 else 0
  | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K

theorem conv_atmR (f : (Fin 6 → ℤ) → ℝ) : f ⋆ᵣ₊ (fun z => if z = 0 then 1 else 0) = f := by
  funext x
  rw [conv_eq, tsum_eq_single x]
  · simp
  · intro y hy
    have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    simp [this]

theorem cpR_succ (K : (Fin 6 → ℤ) → ℝ) (n : ℕ) : cpR K (n + 1) = K ⋆ᵣ₊ cpR K n := by
  cases n with
  | zero => simp only [cpR, Function.iterate_zero, id_eq, conv_atmR]
  | succ n => simp only [cpR, Function.iterate_succ_apply']

theorem summable_mul_sub {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (hf : Summable f) (hg : Summable g) (z : Fin 6 → ℤ) :
    Summable (fun w => f w * g (z - w)) := by
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (hf0 _) (hg0 _)) (fun w => ?_)
    (hf.mul_right (∑' y, g y))
  exact mul_le_mul_of_nonneg_left (hg.le_tsum (z - w) fun j _ => hg0 j) (hf0 w)

theorem ofReal_conv {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (hf : Summable f) (hg : Summable g) (z : Fin 6 → ℤ) :
    ENNReal.ofReal ((f ⋆ᵣ₊ g) z) =
      ((fun y => ENNReal.ofReal (f y)) ⋆ᵣ₊ (fun y => ENNReal.ofReal (g y))) z := by
  rw [conv_eq, conv_eq, ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg (hf0 _) (hg0 _))
    (summable_mul_sub hf0 hg0 hf hg z)]
  exact tsum_congr fun w => ENNReal.ofReal_mul (hf0 _)

theorem conv_nonnegR {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (z : Fin 6 → ℤ) : 0 ≤ (f ⋆ᵣ₊ g) z := by
  rw [conv_eq]
  exact tsum_nonneg fun w => mul_nonneg (hf0 _) (hg0 _)

/-- Real convolution powers of a nonnegative kernel whose powers are summable are nonnegative
and agree with the `ℝ≥0∞` powers. -/
theorem cpR_bridge {K : (Fin 6 → ℤ) → ℝ} (hK0 : ∀ z, 0 ≤ K z) (hKs : Summable K)
    (hs : ∀ n, Summable (cpR K n)) (n : ℕ) :
    (∀ z, 0 ≤ cpR K n z) ∧
      ∀ z, ENNReal.ofReal (cpR K n z) = cp (fun y => ENNReal.ofReal (K y)) n z := by
  induction n with
  | zero =>
    refine ⟨fun z => ?_, fun z => ?_⟩
    · simp only [cpR]; split_ifs <;> norm_num
    · simp only [cpR, cp, atm]; split_ifs <;> simp
  | succ n ih =>
    rw [cpR_succ, cp_succ]
    refine ⟨conv_nonnegR hK0 ih.1, fun z => ?_⟩
    rw [ofReal_conv hK0 ih.1 hKs (hs n)]
    exact conv_congr_right ih.2 z
  where
    conv_congr_right {f : (Fin 6 → ℤ) → ℝ≥0∞} {g g' : (Fin 6 → ℤ) → ℝ≥0∞}
      (h : ∀ z, g z = g' z) (z : Fin 6 → ℤ) : (f ⋆ᵣ₊ g) z = (f ⋆ᵣ₊ g') z := by
      rw [conv_eq, conv_eq]; exact tsum_congr fun y => by rw [h]

/-- A mean-value step for a function with one-sided derivatives. -/
theorem mvt_step {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hd : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ f (Ici 0) x)
    (hder : ∀ x ∈ Ioo a b, derivWithin f (Ici 0) x ≤ M) : f b - f a ≤ M * (b - a) := by
  have hdm : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ f (Icc a b) x := fun x hx =>
    (hd x hx).mono (fun y hy => le_trans ha hy.1)
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (f := f) (C := M)
    (fun x hx => (hdm x hx).continuousWithinAt) ?_ ?_ a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  · rw [interior_Icc]
    intro x hx
    exact ((hd x (Ioo_subset_Icc_self hx)).differentiableAt (Ici_mem_nhds (ha.trans_lt hx.1))
      ).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_lt hx.1))]
    exact hder x hx

/-- The length of an intensity window is at most `1/c` times the drop of `1/χ`. -/
theorem window_len {L : ℕ} {c β : ℝ}
    (hd : ∀ x ∈ Icc 0 β, DifferentiableWithinAt ℝ (chiReal L) (Ici 0) x)
    (hχ : ∀ x ∈ Icc 0 β, 0 < chiReal L x)
    (hG : ∀ x ∈ Icc 0 β, c ≤ flowG L x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ β) :
    c * (t - s) ≤ (chiReal L s)⁻¹ - (chiReal L t)⁻¹ := by
  have hmem : ∀ x ∈ Icc s t, x ∈ Icc 0 β := fun x hx => ⟨hs.trans hx.1, hx.2.trans ht⟩
  have key := mvt_step (f := fun u => (chiReal L u)⁻¹ + c * u) (M := 0) hst hs
    (fun x hx => ((hd x (hmem x hx)).inv (hχ x (hmem x hx)).ne').add
      (differentiableWithinAt_id.const_mul c)) (fun x hx => by
      have hx0 : 0 < x := hs.trans_lt hx.1
      have hxm := hmem x (Ioo_subset_Icc_self hx)
      have hda : DifferentiableAt ℝ (chiReal L) x := (hd x hxm).differentiableAt (Ici_mem_nhds hx0)
      have h1 : HasDerivAt (fun u => (chiReal L u)⁻¹ + c * u)
          (-(deriv (chiReal L) x) / chiReal L x ^ 2 + c * 1) x :=
        (hda.hasDerivAt.inv (hχ x hxm).ne').add ((hasDerivAt_id x).const_mul c)
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx0), h1.deriv]
      have h2 := hG x hxm
      rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at h2
      have hp := pow_pos (hχ x hxm) 2
      rw [le_div_iff₀ hp] at h2
      rw [neg_div, mul_one]
      have : deriv (chiReal L) x / chiReal L x ^ 2 ≥ c := by rwa [ge_iff_le, le_div_iff₀ hp]
      linarith)
  simp only [zero_mul] at key
  linarith

end Auxiliary523

end Z6

end
