module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.ScalarThreeMarkCycleDescentAux
import all Z6.Proofs.ScalarTwoMarkCycleDescentAux

/-!
# Spatial cycle descent at fixed rank

Compare with a small power of the running scale in each row, starting from the H5 error at entry.
The stopped window also gives the separate bound for damping the half-entry data.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary1051
noncomputable section
open Auxiliary411

variable {r R L : ℕ} {T D p : ℝ}

theorem ell (hr : 2 ≤ r) :
    (r : ℝ) * spatialConst (r + 2) = ((r : ℝ) + 4) * spatialConst (r + 3) := by
  have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold spatialConst
  push_cast
  rw [add_sub_cancel_right, show (r : ℝ) + 2 - 1 = r + 1 by ring,
    show (r : ℝ) + 2 + 1 = r + 3 by ring, show (r : ℝ) + 3 - 2 = r + 1 by ring,
    show (r : ℝ) + 3 - 1 = r + 2 by ring, show (r : ℝ) + 3 + 1 = r + 4 by ring]
  field_simp

theorem sigma (hr : 2 ≤ r) (i : ℕ) :
    (r : ℝ) * spatialCycleConst r i =
      ((i : ℝ) + 1) * spatialCycleConst (r+1) (i+1) +
      ((r : ℝ) - i + 1) * spatialCycleConst (r+1) i + 2 * cycleConst r := by
  have hk : ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1) := by
    have h : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
    have hn := sub_pos.mpr h
    unfold cycleConst
    push_cast
    rw [add_sub_cancel_right, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    field_simp
  unfold spatialCycleConst
  push_cast
  linear_combination 2 * hk + ((i : ℝ) + 1) * ((r : ℝ) - i + 1) * ell hr

-- The power-accurate initial values imply the crude bounds for exponent
-- one half, with unchanged constants once L is sufficiently large.
theorem earlyHalf (R : ℕ) {ce Ce ν : ℝ} (hce : 0 < ce) (hCe : 0 < Ce) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ b : ℝ≥0, F20b.EarlyCycleSystem R ν ce 1 Ce L b →
      F20b.EarlyCycleSystem R (1/2) ce 1 Ce L b := by
  obtain ⟨B,hB⟩ := Finite.exists_le (fun k : Fin (R+1) × Fin (R+1) =>
    |cycleConst k.1| + |spatialCycleConst k.1 k.2| +
      |threeMarkConstDistinct k.1| + |threeMarkConstDoubled k.1|)
  refine ⟨max 1 ⌈((Ce + B) / Ce)^2⌉₊, ?_⟩
  intro L hL b E
  obtain ⟨hL,hN⟩ := max_le_iff.mp hL
  have hj := entryJ_pos hL
  have hj1 : entryJ L ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL)
  have hjc := mul_le_of_le_one_right hCe.le (Real.rpow_le_one hj.le hj1 hce.le)
  have cap : Ce + B ≤ Ce * entryJ L ^ (-(1/2 : ℝ)) := by
    rw [entryJ, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
      inv_inv, ← Real.sqrt_eq_rpow, mul_comm, ← div_le_iff₀ hCe]
    apply Real.le_sqrt_of_sq_le
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈((Ce+B)/Ce)^2⌉₊ ≤ rangeCount L by
      have := two_mul_le_rangeCount L
      omega))
  have tri (x k : ℝ) : |x| ≤ |x-k| + |k| := by simpa using abs_add_le (x-k) k
  refine ⟨E.1, ?_⟩
  intro l _ hl hlR
  obtain ⟨hθ,hd,h₂,h₃⟩ := E.2 l hl hlR
  refine ⟨hθ,hd,?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb,hc,he,_,hx,hk⟩ := h₂ i hi
    refine ⟨ha,hb,hc,he,?_,hx,hk⟩
    have H : |cycleConst l| + |spatialCycleConst l i.val| +
        |threeMarkConstDistinct l| + |threeMarkConstDoubled l| ≤ B :=
      hB (⟨l,by omega⟩,⟨i,by omega⟩)
    apply le_trans (add_le_add (tri _ (cycleConst l)) (tri _ (spatialCycleConst l i.val)))
    linarith only [hx,hjc,cap,H,abs_nonneg (threeMarkConstDistinct l),
      abs_nonneg (threeMarkConstDoubled l)]
  intro m hm
  obtain ⟨ha,hb,he,_,hx⟩ := h₃ m hm
  refine ⟨ha,hb,he,?_,hx⟩
  have H : |cycleConst l| + |spatialCycleConst l 0| +
      |threeMarkConstDistinct l| + |threeMarkConstDoubled l| ≤ B :=
    hB (⟨l,by omega⟩,⟨0,by omega⟩)
  let k := if Function.Injective m then threeMarkConstDistinct l else threeMarkConstDoubled l
  have hK : |k| ≤ B := by
    unfold k
    split <;> linarith only [H,abs_nonneg (cycleConst l),abs_nonneg (spatialCycleConst l 0),
      abs_nonneg (threeMarkConstDistinct l),abs_nonneg (threeMarkConstDoubled l)]
  exact (tri _ k).trans ((add_le_add (hx.trans hjc) hK).trans cap)

-- Bound the normalized forcing after removing the two upward terms.
theorem forcing {a x t u y z d A B C : ℝ} (hr : 2 ≤ r) (hd : 0 < d) (hd1 : d ≤ 1)
    (hp : p ≤ 1) (hu : |u| ≤ 10*d)
    (he : |a + (r + t + u) * x - (y + 2 * (1 + u) * z)| ≤ A * d ^ p)
    (hb : |t*x| + |u*x| ≤ B * d ^ p)
    (hc : |z - cycleConst r| ≤ C * d ^ p) :
    |a + r * x - (y + 2 * cycleConst r)| ≤ (A + B + 22*C + 120) * d ^ p := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk : |cycleConst r| ≤ 6 := by
    have h1 : 1 ≤ ((r : ℝ) - 1) * r * (r + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith) (by linarith)) (by linarith)
    unfold cycleConst
    rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
    exact div_le_self (by norm_num) h1
  have h1 : |1+u| ≤ 11 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hu,hd1])
  have h2 : |2 * (1+u) * (z-cycleConst r)| ≤ 22*C*d^p := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hc (abs_nonneg _)
      (by norm_num)).trans
    exact le_of_eq (by ring)
  have h3 : |2 * u * cycleConst r| ≤ 120*d^p := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hk (abs_nonneg _)
      (by positivity)).trans
    linarith only [Real.self_le_rpow_of_le_one hd.le hd1 hp]
  rw [show a + r*x - (y + 2 * cycleConst r) =
       (a + (r+t+u)*x - (y+2*(1+u)*z)) - (t*x + u*x) +
         2*(1+u)*(z-cycleConst r) + 2*u*cycleConst r by ring]
  rw [add_mul (A+B+22*C), add_mul (A+B), add_mul A]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add he ((abs_add_le _ _).trans hb))) h2)) h3)

abbrev spatial (L : ℕ) [NeZero r] (i : Fin r) (x : ℝ) :=
  spatialCycleCoeff L x.toNNReal r i

abbrev residual (L : ℕ) [NeZero r] (i : Fin r) (x : ℝ) :=
  timeDeriv L (spatial L i) x + (r : ℝ) * spatial L i x -
    (((i.val : ℝ) + 1) * spatial L i.succ x +
      ((r : ℝ) - i.val + 1) * spatial L i.castSucc x + 2 * cycleConst r)

private structure Control (L R : ℕ) [NeZero R] (T p D : ℝ) : Prop where
  large : 1 ≤ L
  pos : 0 < D
  pow : 0 < p
  small : p ≤ 1/11
  reg : ∀ b, Post L T b → Regular L b
  top : ∀ b, Post L T b → ∀ i : Fin R, i ≠ 0 →
    |spatial L i b - spatialCycleConst R i.val| ≤ D * flowLambda L b ^ p
  init : ∀ b, Post L T b → flowTime L b = entryS0 L →
    ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R → ∀ i : Fin l, i ≠ 0 →
    |spatial L i b - spatialCycleConst l i.val| ≤ D * flowLambda L b ^ p
  ode : ∀ b, Post L T b → ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R → ∀ i : Fin l, i ≠ 0 →
    DifferentiableAt ℝ (spatial L i) (b : ℝ) ∧ |residual L i b| ≤ D * flowLambda L b ^ p

variable [NeZero R]

private theorem step (H : Control L R T p D) [NeZero r] (hr : 2 ≤ r) (hrR : r < R)
    (i : Fin r) (hi : i ≠ 0) (b : ℝ≥0) (hb : Post L T b)
    (ih : ∀ j : Fin (r+1), j ≠ 0 →
      |spatial L j b - spatialCycleConst (r+1) j.val| ≤ gain R (r+1) * D * flowLambda L b ^ p) :
    |timeDeriv L (spatial L i) b + r * (spatial L i b - spatialCycleConst r i.val)| ≤
      gain R r * D * flowLambda L b ^ p := by
  have hs := ih i.succ (Fin.succ_ne_zero i)
  have hc := ih i.castSucc (fun e => hi (Fin.ext (congrArg (@Fin.val (r+1)) e)))
  have he := (H.ode b hb r hr hrR.le i hi).2
  have h1 : 0 ≤ (i.val : ℝ) + 1 := by positivity
  have h2 : 0 ≤ (r : ℝ) - i.val + 1 := by
    linarith only [show (i.val : ℝ) < r by exact_mod_cast i.isLt]
  rw [show timeDeriv L (spatial L i) b + r * (spatial L i b - spatialCycleConst r i.val) =
    residual L i b + (i.val + 1 : ℝ) * (spatial L i.succ b - spatialCycleConst (r+1) i.succ.val) +
    ((r : ℝ) - i.val + 1) * (spatial L i.castSucc b - spatialCycleConst (r+1) i.castSucc.val) by
      unfold residual
      rw [mul_sub, sigma hr]
      simp only [Fin.val_succ, Fin.val_castSucc]
      ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul, abs_of_nonneg h1, abs_mul, abs_of_nonneg h2]
  apply (add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hs h1))
    (mul_le_mul_of_nonneg_left hc h2)).trans
  have heq : gain R r = ((R : ℝ) + 6) * gain R (r+1) := by
    unfold gain
    rw [show R - r = R - (r+1) + 1 by omega, pow_succ']
  rw [heq]
  have hg := gain_ge R (r+1)
  have hD := mul_nonneg H.pos.le (Real.rpow_nonneg (H.reg b hb).lam.le p)
  have hG := mul_nonneg (zero_le_one.trans hg) hD
  linarith only [mul_le_mul_of_nonneg_right hg hD, hG,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrR.le : (r : ℝ) ≤ R) hG]

-- Rank comparison as in ScalarThreeMarkCycleDescentAux, with two successors.
private theorem Control.bound (H : Control L R T p D) (hr : 2 ≤ r) (hrR : r ≤ R) :
    ∀ [NeZero r], ∀ i : Fin r, i ≠ 0 → ∀ b, Post L T b →
      |spatial L i b - spatialCycleConst r i.val| ≤ gain R r * D * flowLambda L b ^ p := by
  induction hrR using Nat.decreasingInduction with
  | self =>
    intro _ i hi b hb
    simpa only [gain, Nat.sub_self, pow_zero, one_mul] using H.top b hb i hi
  | of_succ l hl ih =>
    intro _ i hi b hb
    have hc := (H.reg b hb).sub
    obtain ⟨x,hx,hxs⟩ := Auxiliary774.exists_start H.large b.coe_nonneg hc hb.2.1
    have post (z : ℝ) (hz : z ∈ Icc x (b : ℝ)) : Post L T ⟨z,hx.1.trans hz.1⟩ := by
      have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hc
      refine ⟨?_, hxs.ge.trans (Auxiliary774.flowTime_le_of_le H.large hx.1 hz.1 hzc),
        (Auxiliary774.flowTime_le_of_le H.large (hx.1.trans hz.1) hz.2 hc).trans hb.2.2⟩
      erw [← ENNReal.ofReal_coe_nnreal]
      exact hzc
    have hD := H.pos
    have hg := zero_lt_one.trans_le (gain_ge R l)
    refine Auxiliary411.compare (a := (l : ℝ)) hx.2 (by exact_mod_cast hr) (mul_pos hg hD)
      H.pow H.small ?_ ?_
    · have hp := post x (left_mem_Icc.mpr hx.2)
      exact (H.init _ hp hxs l hr hl.le i hi).trans
        ((H.reg _ hp).weaken (mul_pos hg hD).le (le_mul_of_one_le_left hD.le (gain_ge R l)) le_rfl)
    intro z hz
    have hp := post z hz
    exact ⟨H.reg _ hp, (H.ode _ hp l hr hl.le i hi).1,
      step H hr hl i hi _ hp (fun j hj => ih (by omega) j hj _ hp)⟩

omit [NeZero R] in
private theorem start {b : ℝ≥0} {δ M c₀ ce Ce ν : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (H : EntryHistory L δ M c₀ K K' T)
    (hc : 0 < c₀) (hce : 0 < ce) (hCe : 0 < Ce) (hp : p ≤ ce)
    (hD : Ce * (c₀⁻¹) ^ ce ≤ D)
    (hb : Post L T b) (h : Regular L b) (he : flowTime L b = entryS0 L)
    (E : F20b.EarlyCycleSystem R ν ce 1 Ce L b)
    (l : ℕ) [NeZero l] (hl : 2 ≤ l) (hlR : l ≤ R) (i : Fin l) (hi : i ≠ 0) :
    |spatial L i b - spatialCycleConst l i.val| ≤ D * flowLambda L b ^ p := by
  have hs := ((E.2 l hl hlR).2.2.1 i hi).2.2.2.2.2.1
  have hj := entryJ_pos hL
  have ht := (H.2 b hb.1 ((half_le_self (by unfold entryS0; positivity : 0 ≤ entryS0 L)).trans
    he.ge) he.le).2.1
  have ht' : entryJ L ≤ c₀⁻¹ * flowLambda L b := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact ht
  apply ((le_add_of_nonneg_left (abs_nonneg _)).trans hs).trans
  calc
    _ ≤ Ce * (c₀⁻¹ * flowLambda L b) ^ ce :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj.le ht' hce.le) hCe.le
    _ = Ce * (c₀⁻¹) ^ ce * flowLambda L b ^ ce := by
      rw [Real.mul_rpow (by positivity) h.lam.le, mul_assoc]
    _ ≤ _ := h.weaken (le_trans (by positivity) hD) hD hp

private theorem damping {δ M c₀ ν P : ℝ} {K K' : ℕ → ℝ} {b s : ℝ≥0}
    (hL : 1 ≤ L) (H : EntryHistory L δ M c₀ K K' T) (hc : 0 < c₀) (hν : 0 < ν)
    (hb : Post L T b) (h : Regular L b)
    (hw : ∃ y : ℝ≥0, y ≤ b ∧ entryS0 L / 2 ≤ flowTime L y ∧
      flowTime L y = flowTime L b - Auxiliary410.window P ν * Real.log (1 / flowLambda L b))
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (he : flowTime L s = entryS0 L / 2) :
    Real.exp (-(flowTime L b - entryS0 L / 2) / 2) * flowLambda L s ^ (-ν) ≤
      Auxiliary410.loss c₀ ν * flowLambda L b ^ P := by
  obtain ⟨y,_,hy,hy'⟩ := hw
  apply Auxiliary410.decay h.lam h.small hc hν _ (by linarith only [hy,hy'])
  have hl := (H.2 s hs he.ge (by rw [he]; linarith [Auxiliary269.one_le_entryS0 hL])).2.1
  apply le_trans _ hl
  have hu := (Auxiliary269.lambda_le_of_stopped hL H hb.1 hb.2.1 hb.2.2).2
  apply (mul_le_mul_of_nonneg_left hu (sq_nonneg c₀)).trans
  field_simp
  exact le_rfl

end
end Auxiliary1051
end Z6
