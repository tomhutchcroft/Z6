module

public import Z6.TwoPoint.Lower.Loss

/-!
# Gaussian weights against two displacement laws
Source: `tp:lower` (second step).
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Lower

/-- The scaled lattice Gaussian. -/
def lat (d ξ : ℝ) (z : Pt) : ℝ := gauss d (ξ⁻¹ • latticeEuclid z)

theorem lat_nonneg (d ξ : ℝ) (z : Pt) : 0 ≤ lat d ξ z := by
  unfold lat gauss heat
  have := Real.pi_pos
  positivity

theorem lat_eq (d ξ : ℝ) (hξ : 0 ≤ ξ) (z : Pt) :
    lat d ξ z = (3 / (Real.pi * (6 * d^2))) ^ 3 *
      Real.exp (-3 * (rad z / ξ) ^ 2 / (6 * d^2)) := by
  unfold lat gauss heat rad
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hξ), inv_mul_eq_div]

theorem prefactor_le {d : ℝ} (hd : 0 < d) : (3 / (Real.pi * (6 * d^2))) ^ 3 ≤ (d ^ 6)⁻¹ := by
  have h1 : 3 / (Real.pi * (6 * d^2)) ≤ (d ^ 2)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three, sq_nonneg d, pow_pos hd 2]
  have h0 : 0 ≤ 3 / (Real.pi * (6 * d^2)) := by positivity
  calc _ ≤ ((d ^ 2)⁻¹) ^ 3 := by gcongr
    _ = _ := by rw [inv_pow, ← pow_mul]

theorem lat_le {d ξ : ℝ} (hd : 0 < d) (hξ : 0 ≤ ξ) (z : Pt) : lat d ξ z ≤ (d ^ 6)⁻¹ := by
  rw [lat_eq d ξ hξ]
  have h : Real.exp (-3 * (rad z / ξ) ^ 2 / (6 * d^2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_div, neg_nonpos]; positivity
  exact (mul_le_of_le_one_right (by positivity) h).trans (prefactor_le hd)

/-- Outside a third of the displacement the weight is negligible. -/
theorem lat_far {d ξ r : ℝ} (hd : 0 < d) (hξ : 0 < ξ) (hr : Real.sqrt d ≤ r / ξ) (z : Pt)
    (hz : r / 3 ≤ rad z) : lat d ξ z ≤ (d ^ 6)⁻¹ * Real.exp (-(1 / (18 * d))) := by
  rw [lat_eq d ξ hξ.le]
  have h0 : Real.sqrt d / 3 ≤ rad z / ξ := by
    calc Real.sqrt d / 3 ≤ r / ξ / 3 := by gcongr
      _ = r / 3 / ξ := by ring
      _ ≤ _ := by gcongr
  have h1 : d / 9 ≤ (rad z / ξ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h0 2
    rw [div_pow, Real.sq_sqrt hd.le] at this
    linarith
  have h : Real.exp (-3 * (rad z / ξ) ^ 2 / (6 * d^2)) ≤ Real.exp (-(1 / (18 * d))) := by
    rw [Real.exp_le_exp]
    have e : -(1 / (18 * d)) = -3 * (d / 9) / (6 * d ^ 2) := by field_simp; norm_num
    rw [e]
    gcongr ?_ / _
    linarith
  exact mul_le_mul (prefactor_le hd) h (Real.exp_pos _).le (by positivity)

theorem rad_sub_ge_two_thirds {r : ℝ} (x z : Pt) (hx : rad x = r) (hz : rad z ≤ r / 3) :
    2 * r / 3 ≤ rad (x - z) := by
  unfold rad at *
  have e : latticeEuclid (x - z) = latticeEuclid x - latticeEuclid z := by
    ext i; simp [latticeEuclid]
  rw [e]
  have := norm_sub_norm_le (latticeEuclid x) (latticeEuclid z)
  linarith

/-- The weighted convolution. Near displacements use the bound `K` on the convolution, far ones the
bound `M` on the weight. -/
theorem weighted_latticeConv_le (g q μ : Pt → ℝ) (hg : ∀ z, 0 ≤ g z) (hgs : Summable g)
    (hq : ∀ z, 0 ≤ q z) (hqμ : ∀ z, q z ≤ μ z) (hμ : HasSum μ 1)
    (x : Pt) (B M K : ℝ) (hB : ∀ z, g z ≤ B) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (h : ∀ z, g z ≤ M ∨ latticeConv q μ (x - z) ≤ K) :
    Summable (fun p : Pt × Pt => g p.1 * (q p.2 * μ (x - p.1 - p.2))) ∧
    ∑' p : Pt × Pt, g p.1 * (q p.2 * μ (x - p.1 - p.2)) ≤ M + K * ∑' z, g z := by
  have hμ0 : ∀ z, 0 ≤ μ z := fun z => (hq z).trans (hqμ z)
  have hqs : Summable q := Summable.of_nonneg_of_le hq hqμ hμ.summable
  have hq1 : ∑' z, q z ≤ 1 := (hqs.tsum_le_tsum hqμ hμ.summable).trans_eq hμ.tsum_eq
  have hprod : Summable fun p : Pt × Pt => q p.2 * μ (x - p.1 - p.2) := by
    have h1 : Summable fun p : Pt × Pt => q p.1 * μ p.2 :=
      hqs.mul_of_nonneg hμ.summable hq hμ0
    let e : Pt × Pt ≃ Pt × Pt :=
      { toFun := fun p => (p.2, x - p.1 - p.2)
        invFun := fun p => (x - p.2 - p.1, p.1)
        left_inv := fun p => Prod.ext (by dsimp only; abel) rfl
        right_inv := fun p => Prod.ext rfl (by dsimp only; abel) }
    exact (e.summable_iff (f := fun p : Pt × Pt => q p.1 * μ p.2)).2 h1
  have hsum : Summable fun p : Pt × Pt => g p.1 * (q p.2 * μ (x - p.1 - p.2)) := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (hg _) (mul_nonneg (hq _) (hμ0 _)))
      (fun p => ?_) (hprod.mul_left B)
    exact mul_le_mul_of_nonneg_right (hB _) (mul_nonneg (hq _) (hμ0 _))
  refine ⟨hsum, ?_⟩
  have hc0 : ∀ y, 0 ≤ latticeConv q μ y := fun y => tsum_nonneg fun u => mul_nonneg (hq _) (hμ0 _)
  have hcs : Summable fun z => latticeConv q μ (x - z) := hprod.prod
  have hc1 : ∑' z, latticeConv q μ (x - z) ≤ 1 := by
    have hsw : Summable (Function.uncurry fun z u : Pt => q u * μ (x - z - u)) := hprod
    have e1 : ∑' z, latticeConv q μ (x - z) = ∑' u, ∑' z, q u * μ (x - z - u) :=
      hsw.tsum_comm.symm
    rw [e1]
    have e2 : ∀ u, ∑' z, q u * μ (x - z - u) = q u := fun u => by
      have : HasSum (fun z => μ (x - z - u)) 1 := by
        have h2 := (Equiv.subLeft (x - u)).hasSum_iff.2 hμ
        have e : (fun z => μ (x - z - u)) = μ ∘ (Equiv.subLeft (x - u)) := by
          funext z
          simp only [Function.comp, Equiv.subLeft_apply]
          congr 1; abel
        rwa [e]
      rw [tsum_mul_left, this.tsum_eq, mul_one]
    simp_rw [e2]
    exact hq1
  rw [hsum.tsum_prod]
  have e3 : ∀ z, ∑' u, g z * (q u * μ (x - z - u)) = g z * latticeConv q μ (x - z) := fun z =>
    tsum_mul_left
  simp only [e3]
  have hgc : ∀ z, g z * latticeConv q μ (x - z) ≤ M * latticeConv q μ (x - z) + K * g z := by
    intro z
    rcases h z with h | h
    · have := mul_le_mul_of_nonneg_right h (hc0 (x - z))
      have := mul_nonneg hK0 (hg z)
      linarith
    · have := mul_le_mul_of_nonneg_left h (hg z)
      have := mul_nonneg hM0 (hc0 (x - z))
      linarith
  have hs2 : Summable fun z => M * latticeConv q μ (x - z) + K * g z :=
    (hcs.mul_left M).add (hgs.mul_left K)
  have hs1 : Summable fun z => g z * latticeConv q μ (x - z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (hg _) (hc0 _)) hgc hs2
  calc _ ≤ ∑' z, (M * latticeConv q μ (x - z) + K * g z) := hs1.tsum_le_tsum hgc hs2
    _ = M * ∑' z, latticeConv q μ (x - z) + K * ∑' z, g z := by
        rw [(hcs.mul_left M).tsum_add (hgs.mul_left K), tsum_mul_left, tsum_mul_left]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hc1 hM0
        linarith

/-- The small cluster at the origin, in the coordinates of the pair. -/
theorem tsum_left (g q μ : Pt → ℝ) (x : Pt) :
    ∑' z : Pt × Pt, g (z.2 - z.1) * (q z.1 * μ (x - z.2)) =
      ∑' p : Pt × Pt, g p.1 * (q p.2 * μ (x - p.1 - p.2)) := by
  let e : Pt × Pt ≃ Pt × Pt :=
    { toFun := fun p => (p.2, p.2 + p.1)
      invFun := fun p => (p.2 - p.1, p.1)
      left_inv := fun p => Prod.ext (by simp) (by simp)
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  rw [← e.tsum_eq]
  refine tsum_congr fun p => ?_
  change g (p.2 + p.1 - p.2) * (q p.2 * μ (x - (p.2 + p.1))) = _
  rw [show p.2 + p.1 - p.2 = p.1 by abel, show x - (p.2 + p.1) = x - p.1 - p.2 by abel]

/-- The small cluster at the target. -/
theorem tsum_right (g q μ : Pt → ℝ) (x : Pt) :
    ∑' z : Pt × Pt, g (z.2 - z.1) * (μ z.1 * q (z.2 - x)) =
      ∑' p : Pt × Pt, g p.1 * (q (-p.2) * μ (x - p.1 - p.2)) := by
  let e : Pt × Pt ≃ Pt × Pt :=
    { toFun := fun p => (x - p.1 - p.2, x - p.2)
      invFun := fun p => (p.2 - p.1, x - p.2)
      left_inv := fun p => Prod.ext (by simp) (by simp)
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  rw [← e.tsum_eq]
  refine tsum_congr fun p => ?_
  change g (x - p.2 - (x - p.1 - p.2)) * (μ (x - p.1 - p.2) * q (x - p.2 - x)) = _
  rw [show x - p.2 - (x - p.1 - p.2) = p.1 by abel, show x - p.2 - x = -p.2 by abel]
  ring

end Z6.TwoPoint.Lower
end
