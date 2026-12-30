module

public import Mathlib

/-!
# A divergent-denominator comparison lemma

If the derivative quotient has a limit and the denominator tends to infinity, then the quotient of
the functions has the same limit (the infinity over infinity case of the rule of de l'Hospital).
-/

public section

open Filter Set
open scoped Topology

namespace Z6

namespace Auxiliary743

private theorem mono_aux {x y : ℝ} (hxy : x ≤ y) {g g' : ℝ → ℝ}
    (hg : ∀ z ∈ Icc x y, HasDerivAt g (g' z) z) (hnn : ∀ z ∈ Icc x y, 0 ≤ g' z) :
    g x ≤ g y := by
  have : MonotoneOn g (Icc x y) := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hg z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(hg z (interior_subset hz)).deriv]; exact hnn z (interior_subset hz))
  exact this (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy

theorem tendsto_div_of_deriv {a c : ℝ} (hac : a < c) {h t h' t' : ℝ → ℝ} {s : ℝ}
    (hh : ∀ x ∈ Ioo a c, HasDerivAt h (h' x) x) (ht : ∀ x ∈ Ioo a c, HasDerivAt t (t' x) x)
    (htpos : ∀ x ∈ Ioo a c, 0 < t' x)
    (htop : Tendsto t (𝓝[<] c) atTop)
    (hlim : Tendsto (fun x => h' x / t' x) (𝓝[<] c) (𝓝 s)) :
    Tendsto (fun x => h x / t x) (𝓝[<] c) (𝓝 s) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have h1 : ∀ᶠ x in 𝓝[<] c, x ∈ Ioo a c ∧ |h' x / t' x - s| < ε / 4 := by
    have hmem : ∀ᶠ x in 𝓝[<] c, x ∈ Ioo a c := Ioo_mem_nhdsLT hac
    refine hmem.and ?_
    have := Metric.tendsto_nhds.1 hlim (ε / 4) hε4
    simpa [Real.dist_eq] using this
  obtain ⟨x0, hx0, hx0s⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h1
  set x1 : ℝ := (x0 + c) / 2 with hx1
  have hx1m : x1 ∈ Ioo x0 c := ⟨by simp only [hx1]; linarith [mem_Iio.1 hx0],
    by simp only [hx1]; linarith [mem_Iio.1 hx0]⟩
  have hbd : ∀ z ∈ Ioo x0 c, |h' z - s * t' z| ≤ ε / 4 * t' z := by
    intro z hz
    obtain ⟨hza, hzb⟩ := hx0s hz
    have htz := htpos z hza
    have : h' z - s * t' z = (h' z / t' z - s) * t' z := by field_simp
    rw [this, abs_mul, abs_of_pos htz]
    exact mul_le_mul_of_nonneg_right hzb.le htz.le
  have hD : ∀ y ∈ Ioo x1 c, |(h y - s * t y) - (h x1 - s * t x1)| ≤ ε / 4 * (t y - t x1) := by
    intro y hy
    have hsub : ∀ z ∈ Icc x1 y, z ∈ Ioo x0 c := fun z hz => ⟨hx1m.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    have hder : ∀ z ∈ Icc x1 y, HasDerivAt (fun w => h w - s * t w) (h' z - s * t' z) z :=
      fun z hz => (hh z (hx0s (hsub z hz)).1).sub ((ht z (hx0s (hsub z hz)).1).const_mul s)
    have hder2 : ∀ z ∈ Icc x1 y, HasDerivAt t (t' z) z := fun z hz => ht z (hx0s (hsub z hz)).1
    have e1 := mono_aux hy.1.le (g := fun w => ε / 4 * t w - (h w - s * t w))
      (g' := fun z => ε / 4 * t' z - (h' z - s * t' z))
      (fun z hz => (hder2 z hz).const_mul (ε / 4) |>.sub (hder z hz))
      (fun z hz => by
        have := hbd z (hsub z hz)
        have := (abs_le.1 this).2
        linarith)
    have e2 := mono_aux hy.1.le (g := fun w => ε / 4 * t w + (h w - s * t w))
      (g' := fun z => ε / 4 * t' z + (h' z - s * t' z))
      (fun z hz => (hder2 z hz).const_mul (ε / 4) |>.add (hder z hz))
      (fun z hz => by
        have := hbd z (hsub z hz)
        have := (abs_le.1 this).1
        linarith)
    rw [abs_le]
    beta_reduce at e1 e2
    constructor <;> linarith
  set M : ℝ := |h x1 - s * t x1| + ε / 4 * |t x1| with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [htop.eventually_gt_atTop (max 0 (4 * M / ε)), Ioo_mem_nhdsLT hx1m.2] with y hty hy
  have hty0 : 0 < t y := lt_of_le_of_lt (le_max_left _ _) hty
  have hty1 : 4 * M / ε < t y := lt_of_le_of_lt (le_max_right _ _) hty
  have hDy := hD y hy
  have hMt : M < ε / 4 * t y := by
    rw [div_lt_iff₀ hε] at hty1
    linarith
  have habs : |h y - s * t y| ≤ M + ε / 4 * t y := by
    have h2 : |h y - s * t y| ≤ |h x1 - s * t x1| + |(h y - s * t y) - (h x1 - s * t x1)| := by
      have := abs_add_le (h x1 - s * t x1) ((h y - s * t y) - (h x1 - s * t x1))
      simpa using this
    have h3 : ε / 4 * (t y - t x1) ≤ ε / 4 * t y + ε / 4 * |t x1| := by
      have := neg_abs_le (t x1)
      nlinarith
    simp only [hM]
    linarith
  rw [Real.dist_eq]
  have e : h y / t y - s = (h y - s * t y) / t y := by field_simp
  rw [e, abs_div, abs_of_pos hty0, div_lt_iff₀ hty0]
  nlinarith

end Auxiliary743

end Z6

end
