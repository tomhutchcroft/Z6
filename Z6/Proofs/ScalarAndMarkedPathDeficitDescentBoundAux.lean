module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.ScalarTwoMarkCycleDescentAux

/-!
# Comparison for scalar and marked path deficits

The stationary part of the comparison function propagates with the exact rank multiplier. Only the
power and initial errors pay a rank-dependent factor when solving the scalar differential
inequalities.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary658
noncomputable section

variable {L n N : ℕ} {x y t D M E : ℝ}

abbrev H (L n : ℕ) [NeZero n] (b : ℝ) := normalizedPathDeficit L b.toNNReal n
abbrev A (L : ℕ) {n : ℕ} [NeZero n] (i : Fin n) (b : ℝ) :=
  normalizedMarkedPathDeficit L b.toNNReal n i

abbrev resH (L n : ℕ) [NeZero n] (b : ℝ) :=
  timeDeriv L (H L n) b + n * H L n b - (((n : ℝ) + 2) * H L (n+1) b + cycleConst (n+2))

abbrev resA (L : ℕ) {n : ℕ} [NeZero n] (i : Fin n) (b : ℝ) :=
  timeDeriv L (A L i) b + ((n : ℝ) + 1) * A L i b -
    (((i.val : ℝ) + 2) * A L i.succ b + ((n : ℝ) - i.val + 1) * A L i.castSucc b +
      threeMarkConstDistinct (n+2))

structure Control (L N : ℕ) [NeZero N] (b M E : ℝ) : Prop where
  top : |H L N b| ≤ M * (N : ℝ) ^ (-(3 : ℤ)) + E
  marked : ∀ i : Fin N, |A L i b| ≤ M * (N : ℝ) ^ (-(3 : ℤ)) + E
  eqn : ∀ (n : ℕ) [NeZero n], n < N → ∀ i : Fin n,
    DifferentiableAt ℝ (H L n) b ∧ DifferentiableAt ℝ (A L i) b ∧
    |resH L n b| ≤ E ∧ |resA L i b| ≤ E

abbrev env (D t z : ℝ) := D * Real.exp ((t - z) / 2)
abbrev base (M : ℝ) (N : ℕ) (a : ℝ) := M / ((N : ℝ) * a * (a+1))
abbrev gain (N n : ℕ) : ℝ := (10 : ℝ) ^ (N-n)

private theorem compare {a B k : ℝ} {f : ℝ → ℝ} (hL : 1 ≤ L)
    (hx : 0 < x) (hxy : x ≤ y) (hy : ENNReal.ofReal y < criticalIntensity L)
    (hi : |f x - k| ≤ B + env D t (flowTime L x))
    (he : ∀ z ∈ Icc x y, DifferentiableAt ℝ f z ∧
      |timeDeriv L f z + a * (f z - k)| ≤ a * B + (a - 1/2) * env D t (flowTime L z)) :
    |f y - k| ≤ B + env D t (flowTime L y) := by
  have side (σ : ℝ) (hσ : |σ| = 1) : σ * (f y - k) ≤ B + env D t (flowTime L y) := by
    let F := fun z => Real.exp (a * flowTime L z) *
      (σ * (f z - k) - (B + env D t (flowTime L z)))
    have hF (z) (hz : z ∈ Icc x y) : DifferentiableAt ℝ F z ∧ deriv F z ≤ 0 := by
      have hz0 := hx.trans_le hz.1
      have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy
      have hg : 0 < deriv (flowTime L) z := by
        rw [Auxiliary774.deriv_flowTime hz0 hzc]
        exact mul_pos (Auxiliary774.flowG_pos' hL hz0.le hzc) (chiReal_pos hzc)
      have hd := (Auxiliary774.differentiableAt_flowTime hz0 hzc).hasDerivAt
      obtain ⟨hf, hs⟩ := he z hz
      have hdF : HasDerivAt F _ z := ((hd.const_mul a).exp).mul
        (((hf.hasDerivAt.sub_const k).const_mul σ).sub
          ((((hd.const_sub t).div_const 2).exp.const_mul D).const_add B))
      refine ⟨hdF.differentiableAt, hdF.deriv.trans_le ?_⟩
      have h := (le_abs_self (σ * (timeDeriv L f z + a * (f z - k)))).trans
        (by rw [abs_mul, hσ, one_mul]; exact hs :
          |σ * (timeDeriv L f z + a * (f z - k))| ≤ a * B + (a-1/2) * env D t (flowTime L z))
      rw [timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hz0),
        derivWithin_of_mem_nhds (Ici_mem_nhds hz0)] at h
      unfold env at h
      field_simp at h
      unfold env
      linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (a * flowTime L z)).le]
    have hm : AntitoneOn F (Icc x y) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (hF z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hF z (interior_subset hz)).1.differentiableWithinAt)
      (fun z hz => (hF z (interior_subset hz)).2)
    have h0 : F x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr ((le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hi)))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
      ((hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy).trans h0) (Real.exp_pos _))
  exact abs_le.mpr ⟨neg_le.mp (by simpa using side (-1) (by simp)),
    by simpa using side 1 (by simp)⟩

private theorem step {a u v X Y Z : ℝ} (hn : n < N) (ha : 1 ≤ a) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hs : u + v = a + 2) (hE : 0 ≤ E) (hX : |X| ≤ E)
    (hY : |Y| ≤ base M N (a+1) + gain N (n+1) * E)
    (hZ : |Z| ≤ base M N (a+1) + gain N (n+1) * E) :
    |X + (u * Y + v * Z)| ≤ a * base M N a + (a-1/2) * (gain N n * E) := by
  have ha' : 0 < a := by linarith
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hb : (a+2) * base M N (a+1) = a * base M N a := by
    unfold base
    rw [show a+1+1 = a+2 by ring]
    field_simp
  have hg : gain N n = 10 * gain N (n+1) := by
    unfold gain
    rw [show N-n = N-(n+1)+1 by omega, pow_succ']
  have h1 := le_mul_of_one_le_left hE
    (show 1 ≤ gain N (n+1) from one_le_pow₀ (by norm_num))
  apply (abs_add_le _ _).trans
  apply (add_le_add hX (abs_add_le _ _)).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  apply (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hY hu)
    (mul_le_mul_of_nonneg_left hZ hv))).trans
  rw [← add_mul, hs, mul_add, hb, hg]
  linarith only [h1, hE, mul_le_mul_of_nonneg_right ha (hE.trans h1)]

theorem products [NeZero n] (hn : n ≤ N) :
    (∏ r ∈ Finset.Ico n N, ((r : ℝ) + 2) / (r : ℝ)) =
      (N : ℝ) * ((N : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) ∧
    (∏ r ∈ Finset.Ico n N, ((r : ℝ) + 3) / ((r : ℝ) + 1)) =
      ((N : ℝ) + 1) * ((N : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn' := NeZero.pos n
  induction N, hn using Nat.le_induction with
  | base => simp [div_self (show (n:ℝ) * (n+1) ≠ 0 by positivity),
      div_self (show ((n:ℝ)+1) * (n+2) ≠ 0 by positivity)]
  | succ k hk ih =>
    have hk' := hn'.trans_le hk
    rw [Finset.prod_Ico_succ_top hk, Finset.prod_Ico_succ_top hk, ih.1, ih.2]
    push_cast
    constructor <;> field_simp <;> ring

abbrev leading (M : ℝ) := 6 * (M + 6)

private theorem cycle_le {r : ℕ} {a : ℝ} (hr : (r : ℝ) = a+1) (ha : 1 ≤ a) :
    |cycleConst r| ≤ 6 / a ^ 3 := by
  have ha' : 0 < a := by linarith
  rw [cycleConst, hr, add_sub_cancel_right, abs_of_pos (by positivity), pow_succ, sq]
  gcongr <;> linarith

private theorem topBound {r : ℕ} {a f : ℝ} (hr : (r : ℝ) = a+1)
    (hN : (1:ℝ) ≤ N) (ha : (N:ℝ) ≤ a) (ha' : a ≤ N+1) (hM : 0 ≤ M)
    (hf : |f| ≤ M * (N : ℝ) ^ (-(3 : ℤ)) + E) :
    |f - cycleConst r| ≤ base (leading M) N a + E := by
  have hn : (0:ℝ) < N := by linarith
  have hp := hn.trans_le ha
  have hk := (cycle_le hr (hN.trans ha)).trans
    (show 6 / a ^ 3 ≤ 6 / (N:ℝ)^3 by gcongr)
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hf
  have h : (M+6) / (N:ℝ)^3 ≤ base (leading M) N a := by
    unfold base leading
    have hprod : a * (a+1) ≤ (2 * N : ℝ) * (3 * N) := by gcongr <;> linarith
    field_simp
    nlinarith only [hprod]
  rw [add_div] at h
  exact (abs_sub _ _).trans (by linarith only [hf,hk,h])

private theorem start {r : ℕ} {a f I : ℝ} (hr : (r : ℝ) = a+1)
    (ha : 1 ≤ a) (hM : 0 ≤ M) (hf : |f| ≤ I) (hi : I + 6 ≤ env D t x) (n : ℕ) :
    |f - cycleConst r| ≤ base M N a + env (gain N n * D) t x := by
  have hk := (cycle_le hr ha).trans (show 6 / a ^ 3 ≤ 6 by
    exact div_le_self (by norm_num) (one_le_pow₀ ha))
  have h := (abs_sub f (cycleConst r)).trans ((add_le_add hf hk).trans hi)
  have h0 : 0 < a := by linarith
  rw [env, mul_assoc]
  exact (h.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h)
    (show 1 ≤ gain N n from one_le_pow₀ (by norm_num)))).trans
      (le_add_of_nonneg_left (by unfold base; positivity))

theorem descend [NeZero N] {I : ℝ} (hL : 1 ≤ L)
    (hx : 0 < x) (hy : ENNReal.ofReal y < criticalIntensity L)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hi : I + 6 ≤ env D t (flowTime L x))
    (initial : ∀ (l : ℕ) [NeZero l], l ≤ N → ∀ i : Fin l, |H L l x| ≤ I ∧ |A L i x| ≤ I)
    (data : ∀ z ∈ Icc x y, Control L N z M (env D t (flowTime L z)))
    (stat : ∀ l : ℕ, 1 ≤ l →
      (l : ℝ) * cycleConst (l+1) = ((l : ℝ)+2) * cycleConst (l+2) + cycleConst (l+2) ∧
      ((l : ℝ)+1) * cycleConst (l+2) = ((l : ℝ)+3) * cycleConst (l+3) + cycleConst (l+3))
    (hn : n ≤ N) :
    ∀ [NeZero n], ∀ z ∈ Icc x y,
      |H L n z - cycleConst (n+1)| ≤ base (leading M) N n + env (gain N n * D) t (flowTime L z) ∧
      ∀ i : Fin n, |A L i z - cycleConst (n+2)| ≤
        base (leading M) N (n+1) + env (gain N n * D) t (flowTime L z) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    intro _ z hz
    have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    rw [gain, Nat.sub_self, pow_zero, one_mul]
    refine ⟨topBound (by push_cast; rfl) hN le_rfl (by linarith) hM (data z hz).top, ?_⟩
    intro i
    exact topBound (by push_cast; ring) hN (by linarith) le_rfl hM ((data z hz).marked i)
  | of_succ l hl ih =>
    intro inst z hz
    have hl0 := NeZero.pos l
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl0
    have hm : 0 ≤ leading M := by unfold leading; positivity
    have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy
    have sub : Icc x z ⊆ Icc x y := Icc_subset_Icc_right hz.2
    have hi' := initial l hl.le
    have eqn (w) (hw : w ∈ Icc x z) := (data w (sub hw)).eqn l hl
    have he (w) : 0 ≤ env D t (flowTime L w) := mul_nonneg hD (Real.exp_pos _).le
    obtain ⟨h1,h2⟩ := stat l hl0
    constructor
    · refine compare (a := (l:ℝ)) hL hx hz.1 hzc
        (start (by push_cast; rfl) hl1 hm (hi' 0).1 hi l) ?_
      intro w hw
      have h := (ih w (sub hw)).1
      rw [Nat.cast_add, Nat.cast_one, env, mul_assoc] at h
      refine ⟨(eqn w hw 0).1, ?_⟩
      have hs := step hl hl1 (by positivity : 0 ≤ (l:ℝ)+2) (le_refl 0)
        (add_zero _) (he w) (eqn w hw 0).2.2.1 h h
      unfold resH env at hs
      unfold env
      convert hs using 2
      · linarith only [h1]
      · ring
    · intro i
      have ha : 1 ≤ (l:ℝ)+1 := by linarith
      refine compare (a := (l:ℝ)+1) hL hx hz.1 hzc
        (start (by push_cast; ring) ha hm (hi' i).2 hi l) ?_
      intro w hw
      have h (j : Fin (l+1)) := (ih w (sub hw)).2 j
      simp only [Nat.cast_add, Nat.cast_one, env, mul_assoc] at h
      have hv : (i.val:ℝ) ≤ l := by exact_mod_cast i.isLt.le
      refine ⟨(eqn w hw i).2.1, ?_⟩
      have hs := step hl ha (by positivity : 0 ≤ (i.val:ℝ)+2)
        (by linarith : 0 ≤ (l:ℝ)-i.val+1) (by ring) (he w)
        (eqn w hw i).2.2.2 (h i.succ) (h i.castSucc)
      unfold resA threeMarkConstDistinct env at hs
      unfold env
      convert hs using 2
      · linarith only [h2]
      · ring

variable {Ce ce p c₀ B : ℝ}

private theorem distinct (i : Fin n) :
    Function.Injective (![0, 1, i.succ.succ] : Fin 3 → Fin (n + 2)) := by
  have h10 : (1 : Fin (n+2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
  have hi0 := Fin.succ_ne_zero i.succ
  have hi1 : i.succ.succ ≠ 1 := Fin.ne_of_val_ne (by simp)
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hi0, Ne.symm hi1]

private theorem cycles {b : ℝ≥0} (hc : F20b.EarlyCycleSystem (N+3) (1/2) ce 1 Ce L b)
    (hn : n < N) (i : Fin n) :
    |normalizedCycleSum L b (n+2) (markVector [0,1]) - cycleConst (n+2)| ≤ Ce * entryJ L ^ ce ∧
    |normalizedCycleSum L b (n+2) (markVector [0,1,i.succ.succ]) -
      threeMarkConstDistinct (n+2)| ≤ Ce * entryJ L ^ ce := by
  have h10 : (1 : Fin (n+2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
  have h := (hc.2 (n+2) (by omega) (by omega)).2.2
  let m : Fin 3 → Fin (n+2) := ![0,1,i.succ.succ]
  have hm : 2 ≤ (Finset.univ.image m).card :=
    Finset.one_lt_card.mpr ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩,
      0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h10⟩
  have h₂ := (h.1 1 h10).2.2.2.2.2.1
  have h₃ := (h.2 m hm).2.2.2.2
  have hl : List.ofFn m = [0,1,i.succ.succ] := by simp [List.ofFn_succ, m]
  dsimp only at h₂ h₃
  rw [Real.toNNReal_coe] at h₂
  rw [hl, ite_eq_left (distinct i : Function.Injective m), Real.toNNReal_coe] at h₃
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h₂, h₃⟩

private theorem perturbed {j a d f s U c k : ℝ} (hj : 0 < j) (hj1 : j ≤ 1)
    (hp : p ≤ ce) (hp' : p ≤ 1/2) (hC : 0 < Ce)
    (hs : |s| ≤ Ce*j) (hf : |f| ≤ Ce*j^(-(1/2):ℝ))
    (he : |d + (a+s)*f - (U+c)| ≤ Ce*j^ce) (hc : |c-k| ≤ Ce*j^ce) :
    |d + a*f - (U+k)| ≤ (2*Ce + Ce*Ce)*j^p := by
  have hm : |s*f| ≤ Ce*Ce*j^p := by
    rw [abs_mul]
    refine (mul_le_mul hs hf (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, show j * j^(-(1/2):ℝ) = j^(1/2:ℝ) by
      nth_rw 1 [← Real.rpow_one j]
      rw [← Real.rpow_add hj]; norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 hp') (by positivity)
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 hp) hC.le
  rw [show d + a*f - (U+k) = (d + (a+s)*f - (U+c)) + (c-k) + -(s*f) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  linarith only [abs_add_le (d + (a+s)*f - (U+c)) (c-k), he, hc, hm, h]

private theorem first_two {a b c d E : ℝ} (h : |a| + |b| + |c| + |d| ≤ E) :
    |a| ≤ E ∧ |b| ≤ E := by
  constructor <;> linarith only [h, abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]

theorem outer_two {a b c d E : ℝ} (h : |a| + |b| + |c| + |d| ≤ E) :
    |a| ≤ E ∧ |d| ≤ E := by
  constructor <;> linarith only [h, abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]

-- H5 evaluates the last normalising factor on the real intensity itself.
private abbrev rawA (L : ℕ) {n : ℕ} [NeZero n] (i : Fin n) (b : ℝ) :=
  markedPathDeficit L b.toNNReal n i / (cycleUnitU L b.toNNReal (n+1) * zetaReal L b)

private theorem eqA [NeZero n] (i : Fin n) {b : ℝ} (hb : 0 ≤ b) :
    A L i b = rawA L i b := by
  unfold A normalizedMarkedPathDeficit rawA
  rw [Real.coe_toNNReal _ hb]

private theorem earlyEq {b : ℝ≥0} (hb : 0 < (b:ℝ))
    (hc : F20b.EarlyCycleSystem (N+3) (1/2) ce 1 Ce L b)
    (hl : F20b.EarlyLossSystem B (N+3) (1/2) ce 1 Ce L b)
    (hj : 0 < entryJ L) (hj1 : entryJ L ≤ 1)
    (hp : p ≤ ce) (hp' : p ≤ 1/2) (hC : 0 < Ce)
    [NeZero n] (hn : n < N) (i : Fin n) :
    DifferentiableAt ℝ (H L n) (b:ℝ) ∧ DifferentiableAt ℝ (A L i) (b:ℝ) ∧
    |resH L n b| ≤ (2*Ce+Ce*Ce)*entryJ L^p ∧ |resA L i b| ≤ (2*Ce+Ce*Ce)*entryJ L^p := by
  have h := hl n (by omega)
  have ha := h.2.2.2.2.2.2 i
  have heq : A L i =ᶠ[𝓝 (b:ℝ)] rawA L i := by
    filter_upwards [Ici_mem_nhds hb] with z hz using eqA i hz
  have hd : DifferentiableAt ℝ (rawA L i) (b:ℝ) := ha.1
  refine ⟨h.2.1, hd.congr_of_eventuallyEq heq, ?_⟩
  let s := ((n+1 : ℕ) : ℝ) * gRate L b + timeDeriv L (flowLambda L) b / flowLambda L b
  have hs : |s| + |vRate L b| + |uRate L b| ≤ Ce*entryJ L := h.1
  have h1 : |s| ≤ Ce*entryJ L := by
    linarith only [hs, abs_nonneg (vRate L b), abs_nonneg (uRate L b)]
  have h2 : |s+vRate L b| ≤ Ce*entryJ L :=
    (abs_add_le _ _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hs)
  have size := ha.2.2
  have hf : |H L n b| ≤ Ce * entryJ L ^ (-(1/2):ℝ) := by
    rw [abs_of_nonneg (show 0 ≤ H L n b from size.1)]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans size.2.2.2.2.1)
  have hg : |A L i b| ≤ Ce * entryJ L ^ (-(1/2):ℝ) := by
    rw [eqA i hb.le, abs_of_nonneg (show 0 ≤ rawA L i b from size.2.2.2.1)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans size.2.2.2.2.1)
  obtain ⟨e₁,e₂⟩ := first_two ha.2.1
  obtain ⟨c₁,c₂⟩ := cycles hc hn i
  constructor
  · apply perturbed hj hj1 hp hp' hC h1 hf _ c₁
    rw [show (n:ℝ)+2 = ((n+2:ℕ):ℝ) by push_cast; rfl]
    exact e₁
  · apply perturbed hj hj1 hp hp' hC h2 hg _ c₂
    rw [show (n:ℝ)+1+(s+vRate L b) = n+s+1+vRate L b by ring]
    rw [eqA i hb.le, eqA i.succ hb.le, eqA i.castSucc hb.le, timeDeriv,
      heq.derivWithin_eq_of_nhds]
    exact e₂

abbrev earlyC (Ce c₀ p : ℝ) := (2*Ce+Ce*Ce) * (c₀⁻¹)^p

theorem earlyControl [NeZero N] {b : ℝ≥0} (hb : 0 < (b:ℝ)) (hL : 1 ≤ L)
    (hN : 2701 ≤ N) (ho : Odd N) (hB : B ≤ M)
    (hc : F20b.EarlyCycleSystem (N+3) (1/2) ce 1 Ce L b)
    (hl : F20b.EarlyLossSystem B (N+3) (1/2) ce 1 Ce L b)
    (hc₀ : 0 < c₀) (hlam : c₀ * entryJ L ≤ flowLambda L b)
    (hpos : 0 < p) (hp : p ≤ ce) (hp' : p ≤ 1/2) (hC : 0 < Ce)
    (hE : earlyC Ce c₀ p * flowLambda L b ^ p ≤ E) :
    Control L N b M E := by
  have hj := entryJ_pos hL
  have hj1 : entryJ L ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL : (1:ℝ) ≤ rangeCount L)
  have hposLam := (mul_pos hc₀ hj).trans_le hlam
  have h : (2*Ce+Ce*Ce) * entryJ L ^ p ≤ E := by
    apply le_trans _ hE
    unfold earlyC
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hposLam.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow hj.le _ hpos.le
    rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact hlam
  have h' : Ce * entryJ L ^ ce ≤ E :=
    (Auxiliary410.weaken hj hj1 (by positivity) (by nlinarith only [hC, sq_nonneg Ce]) hp).trans h
  have htop (i : Fin N) : |H L N b| ≤ M * (N : ℝ)^(-(3:ℤ)) + E ∧
      |A L i b| ≤ M * (N : ℝ)^(-(3:ℤ)) + E := by
    have hs := ((hl N (by omega)).2.2.2.2.2.2 i).2.2
    have hm := (hs.2.2.2.2.2 hN ho).trans
      (add_le_add (mul_le_mul_of_nonneg_right hB (by positivity)) h')
    rw [eqA i hb.le, abs_of_nonneg (show 0 ≤ H L N b from hs.1),
      abs_of_nonneg (show 0 ≤ rawA L i b from hs.2.2.2.1)]
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hm),
      (le_max_right _ _).trans ((le_max_right _ _).trans hm)⟩
  refine ⟨(htop 0).1, fun i => (htop i).2, ?_⟩
  intro n _ hn i
  obtain ⟨df,dg,e,g⟩ := earlyEq hb hc hl hj hj1 hp hp' hC hn i
  exact ⟨df,dg,e.trans h,g.trans h⟩

-- Compare the local power with the backwards exponential at the final time.
private theorem earlier {d u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (hu : 0 ≤ u) (hp : 0 < p) (hp1 : p ≤ 1)
    (hw : u ≤ 2 * Real.log (1/d) → y ≤ 2*d) :
    y ^ p ≤ 2 * d ^ p * Real.exp (u/2) := by
  by_cases h : u ≤ 2 * Real.log (1/d)
  · apply (Real.rpow_le_rpow hy.le (hw h) hp.le).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hp1)
      (by positivity)).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by positivity)))
  · rw [one_div, Real.log_inv] at h
    have h1 : 1 ≤ d * Real.exp (u/2) := by
      rw [← Real.exp_log hd, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    apply (Real.rpow_le_one hy.le hy1 hp.le).trans
    exact h1.trans (mul_le_mul_of_nonneg_right ((Real.self_le_rpow_of_le_one hd.le hd1 hp1).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (by positivity))

abbrev budget (D d p I s t l q : ℝ) :=
  D * (2 * d ^ p) + (I+6) * Real.exp (-(t-s)/2) * l ^ (-q)

theorem localBound {d s l q I u e C : ℝ} (hD : 0 < D) (hI : 0 < I)
    (hd : 0 < d) (hd1 : d ≤ 1) (hl : 0 < l)
    (hy : 0 < y) (hy1 : y ≤ 1) (hu : u ≤ t) (hp : 0 < p) (hp1 : p ≤ 1/2)
    (hw : t-u ≤ 2 * Real.log (1/d) → y ≤ 2*d) (hC : C ≤ D) (he : p ≤ e) :
    C * y ^ e ≤ env (budget D d p I s t l q) t u := by
  apply (Auxiliary410.weaken hy hy1 hD.le hC he).trans
  have h := earlier hd hd1 hy hy1 (sub_nonneg.mpr hu) hp (by linarith) hw
  apply (mul_le_mul_of_nonneg_left h hD.le).trans
  rw [← mul_assoc, env]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem initialBound {d s l q I : ℝ} (hD : 0 < D) (hd : 0 < d)
    (hl : 0 < l) (hl1 : l ≤ 1) (hq : 0 < q) :
    I * l ^ (-q) + 6 ≤ env (budget D d p I s t l q) t s := by
  have h1 : 1 ≤ l ^ (-q) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hl hl1 (neg_nonpos.mpr hq.le)
  have h : (I+6) * Real.exp (-(t-s)/2) * l ^ (-q) * Real.exp ((t-s)/2) =
      (I+6) * l ^ (-q) := by
    rw [neg_div, Real.exp_neg]
    field_simp
  rw [env, budget, add_mul, h]
  exact le_add_of_nonneg_of_le (by positivity) (by linarith only [h1])

abbrev finalC (N : ℕ) (D I q : ℝ) :=
  max q (max (gain N 0 * D * 2) (gain N 0 * (I+6)))

theorem finalBound {d s l q I : ℝ} (hD : 0 < D) (hI : 0 < I)
    (hd : 0 < d) (hl : 0 < l) (hl1 : l ≤ 1) (n N : ℕ) :
    let C := finalC N D I q
    env (gain N n * budget D d p I s t l q) t t ≤
      C * d ^ p + C * Real.exp (-(t-s)/2) * l ^ (-C) := by
  intro C
  have hg : gain N n ≤ gain N 0 := by
    unfold gain
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : gain N n * D * 2 ≤ C :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hD.le) (by norm_num)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have h2 : gain N n * (I+6) ≤ C :=
    (mul_le_mul_of_nonneg_right hg (by positivity)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : q ≤ C := le_max_left _ _
  rw [env, sub_self, zero_div, Real.exp_zero, mul_one, budget, mul_add,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity))
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (neg_le_neg h3)) (by positivity)
      (mul_nonneg (le_trans (by unfold gain; positivity) h2) (by positivity)))

theorem Control.weaken [NeZero N] {F R : ℝ} (h : Control L N x M E) (hm : M ≤ R) (he : E ≤ F) :
    Control L N x R F := by
  have hu := add_le_add (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ (N:ℝ)^(-(3:ℤ)))) he
  refine ⟨h.top.trans hu, fun i => (h.marked i).trans hu, ?_⟩
  intro l _ hl i
  obtain ⟨f,g,r,s⟩ := h.eqn l hl i
  exact ⟨f,g,r.trans he,s.trans he⟩

theorem finish [NeZero N] {δ R T γ I q : ℝ} {K K' : ℕ → ℝ} {βs β : ℝ≥0}
    (hL : 1 ≤ L) (hLc : ⌈c₀⁻¹⌉₊ ≤ L) (history : EntryHistory L δ R c₀ K K' T)
    (hN : 2701 ≤ N) (ho : Odd N) (hB : B ≤ M) (hM : 0 ≤ M)
    (hc₀ : 0 < c₀) (hp : 0 < p) (hpce : p ≤ ce) (hp' : p ≤ 1/2) (hC : 0 < Ce)
    (hD : 0 < D) (hE : earlyC Ce c₀ p ≤ D) (hI : 0 < I) (hq : 0 < q)
    (fixed : EntryFixedRank B (N+3) (1/2) γ ce 1 Ce L)
    (hβs : (βs : ℝ≥0∞) < criticalIntensity L) (hs : flowTime L βs = entryS0 L / 2)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ht : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T)
    (win : ∀ b : ℝ≥0, b ≤ β →
      flowTime L β - flowTime L b ≤ 2 * Real.log (1 / flowLambda L β) →
      flowLambda L b ≤ 2 * flowLambda L β)
    (initial : ∀ (l : ℕ) [NeZero l], l ≤ N → ∀ i : Fin l,
      |normalizedPathDeficit L βs l| ≤ I * flowLambda L βs ^ (-q) ∧
      |normalizedMarkedPathDeficit L βs l i| ≤ I * flowLambda L βs ^ (-q))
    (post : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L b → flowTime L b ≤ T →
      Control L N b M (D * flowLambda L b ^ p))
    (stat : ∀ l : ℕ, 1 ≤ l →
      (l : ℝ) * cycleConst (l+1) = ((l : ℝ)+2) * cycleConst (l+2) + cycleConst (l+2) ∧
      ((l : ℝ)+1) * cycleConst (l+2) = ((l : ℝ)+3) * cycleConst (l+3) + cycleConst (l+3))
    [NeZero n] (hn : n ≤ N) :
    let C := finalC N D I q
    let Θ := C * flowLambda L β ^ p +
      C * Real.exp (-(flowTime L β - flowTime L βs)/2) * flowLambda L βs ^ (-C)
    |normalizedPathDeficit L β n - cycleConst (n+1)| ≤
      leading M / ((N:ℝ)*n*((n:ℝ)+1)) + Θ ∧
    ∀ i : Fin n, |normalizedMarkedPathDeficit L β n i - cycleConst (n+2)| ≤
      leading M / ((N:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) + Θ := by
  have hs0 := Auxiliary269.one_le_entryS0 hL
  have hst : flowTime L βs ≤ flowTime L β := by linarith only [hs0,hs,ht]
  have hxs : ENNReal.ofReal βs < criticalIntensity L := by simpa using hβs
  have hy : ENNReal.ofReal β < criticalIntensity L := by simpa using hβ
  have hxy := Auxiliary774.le_of_flowTime_le hL hxs β.coe_nonneg hst
  have hx : 0 < (βs:ℝ) := by
    have := (history.2 βs hβs hs.ge (by linarith only [hs,hs0])).2.2.2.1
    linarith only [this]
  obtain ⟨hl,hl1⟩ := Auxiliary410.scale hL hLc history hβs hs.ge (hst.trans hT)
  obtain ⟨hd,hd1⟩ := Auxiliary410.scale hL hLc history hβ (hs.ge.trans hst) hT
  let V := budget D (flowLambda L β) p I (flowTime L βs) (flowTime L β) (flowLambda L βs) q
  have hv : 0 ≤ V := by unfold V budget; positivity
  have hi : I * flowLambda L βs ^ (-q) + 6 ≤ env V (flowTime L β) (flowTime L βs) :=
    initialBound hD hd hl hl1 hq
  have ctrl (z : ℝ) (hz : z ∈ Icc (βs:ℝ) (β:ℝ)) :
      Control L N z M (env V (flowTime L β) (flowTime L z)) := by
    have hz0 := hx.trans_le hz.1
    let b : ℝ≥0 := ⟨z,hz0.le⟩
    have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy
    have hb : (b:ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.ofReal_coe_nnreal (p := b)).symm.trans_lt hzc
    have hu := Auxiliary774.flowTime_le_of_le hL hz0.le hz.2 hy
    have hs' := hs.ge.trans (Auxiliary774.flowTime_le_of_le hL hx.le hz.1 hzc)
    obtain ⟨hy₀,hy₁⟩ := Auxiliary410.scale hL hLc history hb hs' (hu.trans hT)
    have hbound : D * flowLambda L b ^ p ≤ env V (flowTime L β) (flowTime L b) :=
      localBound hD hI hd hd1 hl hy₀ hy₁ hu hp hp' (win b hz.2) le_rfl le_rfl
    rcases le_total (entryS0 L) (flowTime L z) with hz'|hz'
    · exact (post b hb hz' (hu.trans hT)).weaken le_rfl hbound
    obtain ⟨_,hc,he⟩ := fixed.2.2.2.2 b hb (by change entryS0 L / 8 ≤ flowTime L z; linarith only [hs',hs0]) hz'
    exact earlyControl (b := b) hz0 hL hN ho hB hc he hc₀ (history.2 b hb hs' hz').2.1 hp hpce hp' hC
      ((mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hy₀.le _)).trans hbound)
  have hi' (l : ℕ) [NeZero l] (hl' : l ≤ N) (i : Fin l) :
      |H L l βs| ≤ I * flowLambda L βs ^ (-q) ∧ |A L i βs| ≤ I * flowLambda L βs ^ (-q) := by
    simpa only [H,A,Real.toNNReal_coe] using initial l hl' i
  obtain ⟨h₁,h₂⟩ := descend hL hx hy hM hv hi hi' ctrl stat hn β (right_mem_Icc.mpr hxy)
  have hfin := finalBound (p := p) (s := flowTime L βs) (t := flowTime L β) (q := q)
    hD hI hd hl hl1 n N
  simp only [H,A,Real.toNNReal_coe,base,show (n:ℝ)+1+1 = n+2 by ring] at h₁ h₂
  exact ⟨h₁.trans (add_le_add le_rfl hfin), fun i => (h₂ i).trans (add_le_add le_rfl hfin)⟩

end
end Auxiliary658
end Z6
