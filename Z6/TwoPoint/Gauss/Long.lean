module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Lattice

/-!
# The long displacement
Source: `tp:long`.
-/

public section
open MeasureTheory Filter Set
open scoped Topology

namespace Z6.TwoPoint.Gauss

theorem summable_latticeConv {P μ : Pt → ℝ} (hP : ∀ x, 0 ≤ P x) (hPs : Summable P)
    (hm : ∀ x, 0 ≤ μ x) (hs : HasSum μ 1) (y : Pt) :
    Summable fun u => P u * μ (y - u) := by
  refine Summable.of_nonneg_of_le (fun u => mul_nonneg (hP u) (hm _)) (fun u => ?_) hPs
  have h1 : μ (y - u) ≤ 1 := hs.tsum_eq ▸ hs.summable.le_tsum (y - u) (fun j _ => hm j)
  exact mul_le_of_le_one_right (hP u) h1

/-- Source: `tp:long`, step 1. -/
theorem cut_conv {P μ : Pt → ℝ} (hP : ∀ x, 0 ≤ P x) (hPs : Summable P)
    (hm : ∀ x, 0 ≤ μ x) (hs : HasSum μ 1)
    {a B D z : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 < D) (hz : 0 < z)
    (hw : WeakBound a B μ) (hPz : (∑' x, P x) ≤ z) (hPD : ∀ x, a * P x ≤ D) (y : Pt) :
    a * latticeConv P μ y ≤ (1 + B) * D ^ (3/4 : ℝ) * z ^ (1/4 : ℝ) := by
  set s : ℝ := (D / z) ^ (3/4 : ℝ) with hsdef
  have hs0 : 0 < s := by positivity
  have hsz : s * z = D ^ (3/4 : ℝ) * z ^ (1/4 : ℝ) := by
    rw [hsdef, Real.div_rpow hD.le hz.le]
    have : z = z ^ (3/4 : ℝ) * z ^ (1/4 : ℝ) := by
      rw [← Real.rpow_add hz]; norm_num
    have h3 : 0 < z ^ (3/4 : ℝ) := by positivity
    field_simp
    nth_rewrite 1 [this]
    ring
  have hsD : D * (1 / s) ^ (1/3 : ℝ) = D ^ (3/4 : ℝ) * z ^ (1/4 : ℝ) := by
    have e : (1 / s) ^ (1/3 : ℝ) = (z / D) ^ (1/4 : ℝ) := by
      rw [hsdef, one_div, ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [e, Real.div_rpow hz.le hD.le]
    have : D = D ^ (3/4 : ℝ) * D ^ (1/4 : ℝ) := by
      rw [← Real.rpow_add hD]; norm_num
    have h3 : 0 < D ^ (1/4 : ℝ) := by positivity
    field_simp
    nth_rewrite 1 [this]
    ring
  have hfin : {v : Pt | s / a ≤ μ v}.Finite := by
    have h := hs.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (div_pos hs0 ha))
    simpa [Filter.eventually_cofinite, not_lt] using h
  set T := hfin.toFinset with hT
  have hTc : (T.card : ℝ) * (s / a) ≤ 1 := by
    calc (T.card : ℝ) * (s / a) = ∑ v ∈ T, s / a := by simp
      _ ≤ ∑ v ∈ T, μ v := Finset.sum_le_sum fun v hv => by simpa [hT] using hv
      _ ≤ 1 := hs.tsum_eq ▸ hs.summable.sum_le_tsum T (fun j _ => hm j)
  have hTm : ∑ v ∈ T, μ v ≤ B * (1 / s) ^ (1/3 : ℝ) := by
    have hq : (T.card : ℝ) / a ≤ 1 / s := by
      rw [le_div_iff₀ hs0]
      calc (T.card : ℝ) / a * s = T.card * (s / a) := by ring
        _ ≤ 1 := hTc
    exact (hw T).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hq (by norm_num)) hB)
  have hg : HasSum (fun u : Pt => if y - u ∈ T then D * μ (y - u) else 0)
      (∑ v ∈ T, D * μ v) := by
    have h0 : HasSum (fun v : Pt => if v ∈ T then D * μ v else 0) (∑ v ∈ T, D * μ v) := by
      have : HasSum (fun v : Pt => if v ∈ T then D * μ v else 0)
          (∑ v ∈ T, if v ∈ T then D * μ v else 0) :=
        hasSum_sum_of_ne_finset_zero (fun b hb => by simp [hb])
      convert this using 1
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    exact (Equiv.subLeft y).hasSum_iff.mpr h0
  have hsum := summable_latticeConv hP hPs hm hs y
  have hle : a * latticeConv P μ y ≤ s * (∑' x, P x) + ∑ v ∈ T, D * μ v := by
    rw [latticeConv, ← tsum_mul_left, ← tsum_mul_left, ← hg.tsum_eq,
      ← (hPs.mul_left s).tsum_add hg.summable]
    refine (hsum.mul_left a).tsum_le_tsum (fun u => ?_) ((hPs.mul_left s).add hg.summable)
    by_cases hu : y - u ∈ T
    · simp only [hu, ite_true]
      have := mul_le_mul_of_nonneg_right (hPD u) (hm (y - u))
      have h2 := mul_nonneg hs0.le (hP u)
      nlinarith
    · simp only [hu, ite_false, add_zero]
      have h1 : μ (y - u) < s / a := by simpa [hT] using hu
      have h2 : a * μ (y - u) ≤ s := by rw [lt_div_iff₀ ha] at h1; linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (hP u)]
  rw [← Finset.mul_sum] at hle
  have h1 : s * (∑' x, P x) ≤ s * z := by gcongr
  have h2 : D * ∑ v ∈ T, μ v ≤ B * (D ^ (3/4 : ℝ) * z ^ (1/4 : ℝ)) := by
    calc D * ∑ v ∈ T, μ v ≤ D * (B * (1 / s) ^ (1/3 : ℝ)) := by gcongr
      _ = B * (D * (1 / s) ^ (1/3 : ℝ)) := by ring
      _ = _ := by rw [hsD]
  rw [hsz] at h1
  linarith

theorem latticeConv_comm (f g : Pt → ℝ) (y : Pt) : latticeConv f g y = latticeConv g f y := by
  rw [latticeConv, latticeConv, ← (Equiv.subLeft y).tsum_eq]
  exact tsum_congr fun u => by simp [mul_comm]

/-- Source: `tp:long`. -/
theorem longLeg_aux (μ p : Pt → ℝ) (hm : ∀ x, 0 ≤ μ x) (hs : HasSum μ 1)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ μ x)
    (a B r D δ ℓ : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (hD : 0 < D) (hd : 0 < δ) (hl : 0 < ℓ) (hw : WeakBound a B μ)
    (hdp : (∑' x, p x) ≤ δ)
    (hmax : ∀ x, r / 3 ≤ rad x → a * μ x ≤ D)
    (htail : (∑' x, if r / 3 ≤ rad x then μ x else 0) ≤ ℓ)
    (y : Pt) (hy : 2 * r / 3 ≤ rad y) :
    a * latticeConv p μ y ≤ D*δ + (1+B) * D^(3/4 : ℝ) * δ^(1/4 : ℝ) ∧
    a * latticeConv μ μ y ≤ 2 * (1+B) * D^(3/4 : ℝ) * ℓ^(1/4 : ℝ) := by
  have hps : Summable p :=
    Summable.of_nonneg_of_le (fun x => (hp x).1) (fun x => (hp x).2) hs.summable
  have hshort : ∀ u, ¬ r / 3 ≤ rad u → r / 3 ≤ rad (y - u) := fun u hu => by
    have := rad_le_add y u
    push Not at hu
    linarith
  constructor
  · set P : Pt → ℝ := fun x => if r / 3 ≤ rad x then p x else 0 with hPdef
    have hP0 : ∀ x, 0 ≤ P x := fun x => by simp only [hPdef]; split_ifs <;> simp [(hp x).1]
    have hPp : ∀ x, P x ≤ p x := fun x => by simp only [hPdef]; split_ifs <;> simp [(hp x).1]
    have hPs : Summable P := Summable.of_nonneg_of_le hP0 hPp hps
    have h1 := cut_conv hP0 hPs hm hs ha hB hD hd hw
      ((hPs.tsum_le_tsum hPp hps).trans hdp)
      (fun x => by
        by_cases hx : r / 3 ≤ rad x
        · simp only [hPdef, hx, ite_true]
          exact (mul_le_mul_of_nonneg_left (hp x).2 ha.le).trans (hmax x hx)
        · simp only [hPdef, hx, ite_false, mul_zero]; exact hD.le) y
    have h2 : a * latticeConv p μ y ≤ D * (∑' x, p x) + a * latticeConv P μ y := by
      rw [latticeConv, latticeConv, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hps.mul_left D).tsum_add ((summable_latticeConv hP0 hPs hm hs y).mul_left a)]
      refine ((summable_latticeConv (fun x => (hp x).1) hps hm hs y).mul_left a).tsum_le_tsum
        (fun u => ?_) ((hps.mul_left D).add ((summable_latticeConv hP0 hPs hm hs y).mul_left a))
      by_cases hu : r / 3 ≤ rad u
      · simp only [hPdef, hu, ite_true]
        linarith [mul_nonneg hD.le (hp u).1]
      · simp only [hPdef, hu, ite_false, zero_mul, mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_right (hmax _ (hshort u hu)) (hp u).1]
    have h3 : D * (∑' x, p x) ≤ D * δ := by gcongr
    linarith
  · set P : Pt → ℝ := fun x => if r / 3 ≤ rad x then μ x else 0 with hPdef
    have hP0 : ∀ x, 0 ≤ P x := fun x => by simp only [hPdef]; split_ifs <;> simp [hm x]
    have hPp : ∀ x, P x ≤ μ x := fun x => by simp only [hPdef]; split_ifs <;> simp [hm x]
    have hPs : Summable P := Summable.of_nonneg_of_le hP0 hPp hs.summable
    have h1 := cut_conv hP0 hPs hm hs ha hB hD hl hw htail
      (fun x => by
        by_cases hx : r / 3 ≤ rad x
        · simp only [hPdef, hx, ite_true]; exact hmax x hx
        · simp only [hPdef, hx, ite_false, mul_zero]; exact hD.le) y
    have hsP := summable_latticeConv hP0 hPs hm hs y
    have hsP' : Summable fun u => μ u * P (y - u) := by
      have := (Equiv.subLeft y).summable_iff.mpr hsP
      refine this.congr fun u => ?_
      simp [mul_comm]
    have h2 : latticeConv μ μ y ≤ latticeConv P μ y + latticeConv P μ y := by
      nth_rewrite 2 [latticeConv_comm P μ y]
      rw [latticeConv, latticeConv, latticeConv, ← hsP.tsum_add hsP']
      refine (summable_latticeConv hm hs.summable hm hs y).tsum_le_tsum (fun u => ?_) (hsP.add hsP')
      by_cases hu : r / 3 ≤ rad u
      · have := mul_nonneg (hm u) (hP0 (y - u))
        simp only [hPdef, hu, ite_true] at this ⊢
        linarith
      · simp only [hPdef, hu, hshort u hu, ite_true, ite_false, zero_mul, zero_add, le_refl]
    have h3 := mul_le_mul_of_nonneg_left h2 ha.le
    linarith

end Z6.TwoPoint.Gauss
