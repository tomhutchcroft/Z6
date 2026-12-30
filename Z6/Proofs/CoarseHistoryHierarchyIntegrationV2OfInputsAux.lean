module

public import Mathlib
public import Z6.Defs.Sec7
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Descent on a coarse time interval

An integrating factor gives the positive comparison for each rank directly in intensity.
-/

@[expose] public section

open MeasureTheory Set Classical
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2843

noncomputable section

variable {L N n : ℕ} {s t : ℝ} {E : ℝ → ℝ}

/-- Conditions on the time variable and a common allowance for source errors.
The allowance may decay at rate up to one half in susceptibility time. -/
structure Window (L : ℕ) (s t : ℝ) (E : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc s t, 0 < x
  speed : ∀ x ∈ Icc s t, 0 < deriv (flowTime L) x
  nonneg : ∀ x ∈ Icc s t, 0 ≤ E x
  decay : ∀ x ∈ Icc s t, ∃ v, HasDerivAt E (v * deriv (flowTime L) x) x ∧ -(E x) / 2 ≤ v

private theorem upper {f : ℝ → ℝ} {d B W : ℝ} (hw : Window L s t E)
    (hd : 1 ≤ d) (hW : 0 ≤ W) (hi : f s ≤ B + W * E s)
    (hf : ∀ x ∈ Icc s t, DifferentiableAt ℝ f x ∧
      timeDeriv L f x + d * f x ≤ d * B + W * E x / 2) :
    ∀ x ∈ Icc s t, f x ≤ B + W * E x := by
  let T := flowTime L
  let g := fun x => Real.exp (d * T x) * (f x - (B + W * E x))
  have hg (x : ℝ) (hx : x ∈ Icc s t) : ∃ v, HasDerivAt g v x ∧ v ≤ 0 := by
    obtain ⟨v, hv, hv'⟩ := hw.decay x hx
    obtain ⟨hf', hbound⟩ := hf x hx
    have hp : 0 < deriv T x := hw.speed x hx
    have ht := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
    refine ⟨_, (ht.const_mul d).exp.mul (hf'.hasDerivAt.sub ((hv.const_mul W).const_add B)), ?_⟩
    rw [timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds (hw.pos x hx)),
      derivWithin_of_mem_nhds (Ici_mem_nhds (hw.pos x hx))] at hbound
    have h1 : deriv f x / deriv T x + d * (f x - (B + W * E x)) - W * v ≤ 0 := by
      linarith only [hbound, mul_le_mul_of_nonneg_left hv' hW,
        mul_le_mul_of_nonneg_right hd (mul_nonneg hW (hw.nonneg x hx))]
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (d * T x)).le
      (mul_nonpos_of_nonneg_of_nonpos hp.le h1)
    rw [mul_sub, mul_add, mul_div_cancel₀ _ hp.ne'] at h2
    change Real.exp (d * T x) * (d * deriv T x) * (f x - (B + W * E x)) +
      Real.exp (d * T x) * (deriv f x - W * (v * deriv T x)) ≤ 0
    linarith only [h2]
  have hm : AntitoneOn g (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hg x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨v, hv, h⟩ := hg x (interior_subset hx)
      rwa [hv.deriv]
  intro x hx
  have h0 : g s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hi)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    ((hm ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1).trans h0) (Real.exp_pos _))

theorem compare {f : ℝ → ℝ} {d B W : ℝ} (hw : Window L s t E)
    (hd : 1 ≤ d) (hW : 0 ≤ W) (hi : |f s| ≤ B + W * E s)
    (hf : ∀ x ∈ Icc s t, DifferentiableAt ℝ f x ∧
      |timeDeriv L f x + d * f x| ≤ d * B + W * E x / 2) :
    ∀ x ∈ Icc s t, |f x| ≤ B + W * E x := by
  intro x hx
  refine abs_le'.mpr ⟨upper hw hd hW (abs_le'.mp hi).1
    (fun y hy => ⟨(hf y hy).1, (abs_le'.mp (hf y hy).2).1⟩) x hx, ?_⟩
  refine upper (f := fun y => -f y) hw hd hW (abs_le'.mp hi).2 ?_ x hx
  intro y hy
  have h := (abs_le'.mp (hf y hy).2).2
  refine ⟨(hf y hy).1.neg, ?_⟩
  have hy' := Ici_mem_nhds (hw.pos y hy)
  simp only [timeDeriv, derivWithin_of_mem_nhds hy'] at h ⊢
  change deriv (-f) y / _ + _ ≤ _
  rw [((hf y hy).1.hasDerivAt.neg).deriv, neg_div, mul_neg, ← neg_add]
  exact h

/-- A single error scale includes both the persistent forcing and the initial transient. -/
def allowance (L : ℕ) (a p q x : ℝ) := p + Real.exp (-(flowTime L x - a) / 2) * q

theorem window_of_bounds {a p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ x ∈ Icc s t, 0 < x ∧ ENNReal.ofReal x < criticalIntensity L ∧ 0 < flowG L x) :
    Window L s t (allowance L a p q) := by
  have speed (x : ℝ) (hx : x ∈ Icc s t) : 0 < deriv (flowTime L) x := by
    obtain ⟨hpos, hsub, hg⟩ := h x hx
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hpos), derivWithin_flowTime hpos.le hsub]
    exact mul_pos hg (chiReal_pos hsub)
  refine ⟨fun x hx => (h x hx).1, speed, fun _ _ => by unfold allowance; positivity, ?_⟩
  intro x hx
  have ht := (differentiableAt_of_deriv_ne_zero (speed x hx).ne').hasDerivAt
  refine ⟨-Real.exp (-(flowTime L x - a) / 2) * q / 2, ?_, ?_⟩
  · convert (((((ht.sub_const a).neg).div_const 2).exp.mul_const q).const_add p) using 1
    · rfl
    simp only [Pi.neg_apply]
    ring
  · unfold allowance
    linarith only [hp]

def QH (N n : ℕ) := (N : ℝ) * ((N : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))

def QA (N n : ℕ) := ((N : ℝ) + 1) * ((N : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))

def retained (N : ℕ) (B : ℝ) (F : ℕ → ℝ) (n : ℕ) :=
  (((N : ℝ) + 1) / ((n : ℝ) + 1)) * B + (∑ r ∈ Finset.Ico n N, F r) / ((n : ℝ) + 1)

def Ksrc (N : ℕ) (B : ℝ) (r : ℕ) := (2 * QA N (r + 1) + QH N r) * B

def Xsrc (N : ℕ) (B : ℝ) (r : ℕ) := 2 * QH N r * B

private theorem retained_step (hn : n < N) (B : ℝ) (F : ℕ → ℝ) :
    ((n : ℝ) + 1) * retained N B F n = ((n : ℝ) + 2) * retained N B F (n+1) + F n := by
  unfold retained
  rw [Finset.sum_eq_sum_Ico_succ_bot hn]
  push_cast
  field_simp
  ring

private theorem qh_step (N : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * QH N n = ((n : ℝ) + 2) * QH N (n+1) := by
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold QH
  push_cast
  field_simp
  ring

private theorem qa_step (N n : ℕ) :
    ((n : ℝ) + 1) * QA N n = ((n : ℝ) + 3) * QA N (n+1) := by
  unfold QA
  push_cast
  field_simp
  ring

def W (N n : ℕ) : ℝ := (8 * ((N : ℝ) + 4)) ^ (N-n)

private theorem W_one (N n : ℕ) : 1 ≤ W N n :=
  one_le_pow₀ (by linarith [(Nat.cast_nonneg (α := ℝ) N)])

private theorem W_step (hn : n < N) {e : ℝ} (he : 0 ≤ e) :
    ((n : ℝ) + 3) * (W N (n+1) * e) + e ≤ W N n * e / 4 := by
  have h := W_one N (n+1)
  have h' : W N n = 8 * ((N : ℝ) + 4) * W N (n+1) := by
    unfold W
    rw [show N-n = N-(n+1)+1 by omega, pow_succ']
  rw [h']
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn.le
  have hh : e ≤ W N (n+1) * e := le_mul_of_one_le_left he h
  linarith only [mul_le_mul_of_nonneg_right hn' (he.trans hh), hh, he,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (he.trans hh)]

/-- The four path discrepancies as functions of intensity, in the order H, A, K, ξ. -/
structure Paths where
  H : (n : ℕ) → [NeZero n] → ℝ → ℝ
  A : (n : ℕ) → [NeZero n] → Fin n → ℝ → ℝ
  K : (n : ℕ) → [NeZero n] → ℝ → ℝ
  X : (n : ℕ) → [NeZero n] → ℝ → ℝ

variable {P : Paths} {B : ℝ}

def Paths.Point (P : Paths) (n : ℕ) [NeZero n] (x H A K X : ℝ) :=
  |P.H n x| ≤ H ∧ (∀ i, |P.A n i x| ≤ A) ∧ |P.K n x| ≤ K ∧ |P.X n x| ≤ X

def Paths.Bounded (P : Paths) (N : ℕ) (B : ℝ) (n : ℕ) [NeZero n] (x e : ℝ) :=
  P.Point n x (QH N n * B + e) (QA N n * B + e)
    (retained N B (Ksrc N B) n + 16 * e) (retained N B (Xsrc N B) n + 16 * e)

/-- One row of the triangular system, with the stationary values already subtracted. -/
def Row (L : ℕ) (f : ℝ → ℝ) (x d source e : ℝ) :=
  DifferentiableAt ℝ f x ∧ |timeDeriv L f x + d * f x - source| ≤ e

def Paths.Rows (P : Paths) (L n : ℕ) [NeZero n] (x e : ℝ) :=
  Row L (P.H n) x n (((n : ℝ) + 2) * P.H (n+1) x) e ∧
  (∀ i : Fin n, Row L (P.A n i) x (n+1)
    (((i.val : ℝ) + 2) * P.A (n+1) i.succ x +
      ((n : ℝ) - i.val + 1) * P.A (n+1) i.castSucc x) e) ∧
  Row L (P.K n) x (n+1)
    (((n : ℝ) + 2) * P.K (n+1) x + 2 * P.A (n+1) (Fin.last n) x + P.H n x) e ∧
  Row L (P.X n) x (n+1) (((n : ℝ) + 2) * P.X (n+1) x + 2 * P.H n x) e

private theorem row_le {f : ℝ → ℝ} {x d source e : ℝ}
    (h : Row L f x d source e) :
    |timeDeriv L f x + d * f x| ≤ |source| + e := by
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans h.2]

private theorem scale_abs {a x m : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ m) : |a*x| ≤ a*m := by
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hx ha

private theorem first_step [NeZero n] (hn : n < N) (hw : Window L s t E)
    (hi : P.Point n s (E s) (E s) (E s) (E s)) (hB : 0 ≤ B)
    (h : ∀ x ∈ Icc s t, P.Rows L n x (E x))
    (ih : ∀ x ∈ Icc s t, P.Bounded N B (n+1) x (W N (n+1) * E x)) :
    ∀ x ∈ Icc s t, |P.H n x| ≤ QH N n * B + W N n * E x ∧
      ∀ i, |P.A n i x| ≤ QA N n * B + W N n * E x := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have he : 0 ≤ E s := (abs_nonneg _).trans hi.1
  have he' := le_mul_of_one_le_left he (W_one N n)
  have hw₀ := zero_le_one.trans (W_one N n)
  intro y hy
  constructor
  · refine compare hw hn₁ hw₀ (hi.1.trans (he'.trans (le_add_of_nonneg_left
      (show 0 ≤ QH N n * B by unfold QH; positivity)))) ?_ y hy
    intro x hx
    have hr := (h x hx).1
    refine ⟨hr.1, (row_le hr).trans ?_⟩
    have hm := scale_abs (show 0 ≤ (n : ℝ) + 2 by positivity) (ih x hx).1
    have he₀ := hw.nonneg x hx
    have hs := W_step hn he₀
    rw [← mul_assoc _ (QH N n), qh_step N (NeZero.pos n)]
    linarith only [hs, hm, mul_nonneg hw₀ he₀,
      mul_nonneg (zero_le_one.trans (W_one N (n+1))) he₀]
  · intro i
    refine compare hw (by linarith only [hn₁] : 1 ≤ (n : ℝ) + 1) hw₀
      ((hi.2.1 i).trans (he'.trans (le_add_of_nonneg_left
        (show 0 ≤ QA N n * B by unfold QA; positivity)))) ?_ y hy
    intro x hx
    have hr := (h x hx).2.1 i
    refine ⟨hr.1, (row_le hr).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)⟩
    have h₁ := scale_abs (show 0 ≤ (i.val : ℝ) + 2 by positivity) ((ih x hx).2.1 i.succ)
    have h₂ := scale_abs (show 0 ≤ (n : ℝ) - i.val + 1 by
      linarith only [show (i.val : ℝ) ≤ n by exact_mod_cast i.isLt.le])
      ((ih x hx).2.1 i.castSucc)
    rw [← mul_assoc _ (QA N n), qa_step]
    linarith only [h₁, h₂, W_step hn (hw.nonneg x hx), mul_nonneg hw₀ (hw.nonneg x hx)]

private theorem step [NeZero n] (hn : n < N) (hw : Window L s t E)
    (hi : P.Point n s (E s) (E s) (E s) (E s)) (hB : 0 ≤ B)
    (h : ∀ x ∈ Icc s t, P.Rows L n x (E x))
    (ih : ∀ x ∈ Icc s t, P.Bounded N B (n+1) x (W N (n+1) * E x)) :
    ∀ x ∈ Icc s t, P.Bounded N B n x (W N n * E x) := by
  have first := first_step hn hw hi hB h ih
  have hw₀ := zero_le_one.trans (W_one N n)
  have hw₁ : 1 ≤ 16 * W N n := by linarith only [W_one N n]
  have hw₂ := zero_le_one.trans hw₁
  have he : 0 ≤ E s := (abs_nonneg _).trans hi.1
  have he' := le_mul_of_one_le_left he hw₁
  have hd : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpos (F : ℕ → ℝ) (hp : ∀ r, 0 ≤ F r) : 0 ≤ retained N B F n :=
    add_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg (fun r _ => hp r)) (by positivity))
  intro y hy
  refine ⟨(first y hy).1, (first y hy).2, ?_, ?_⟩
  · rw [← mul_assoc]
    refine compare hw hd hw₂ (hi.2.2.1.trans (he'.trans (le_add_of_nonneg_left
      (hpos (Ksrc N B) (fun r => by unfold Ksrc QA QH; positivity))))) ?_ y hy
    intro x hx
    have hr := (h x hx).2.2.1
    refine ⟨hr.1, (row_le hr).trans ?_⟩
    have h₁ := scale_abs (show 0 ≤ (n : ℝ) + 2 by positivity) (ih x hx).2.2.1
    have h₂ := scale_abs (show (0 : ℝ) ≤ 2 by norm_num) ((ih x hx).2.1 (Fin.last n))
    have h₃ := (first x hx).1
    have hm := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    have he₀ := hw.nonneg x hx
    rw [retained_step hn, Ksrc]
    linarith only [hm, W_step hn he₀, mul_nonneg hw₀ he₀, he₀,
      mul_nonneg (zero_le_one.trans (W_one N (n+1))) he₀]
  · rw [← mul_assoc]
    refine compare hw hd hw₂ (hi.2.2.2.trans (he'.trans (le_add_of_nonneg_left
      (hpos (Xsrc N B) (fun r => by unfold Xsrc QH; positivity))))) ?_ y hy
    intro x hx
    have hr := (h x hx).2.2.2
    refine ⟨hr.1, (row_le hr).trans ?_⟩
    have h₁ := scale_abs (show 0 ≤ (n : ℝ) + 2 by positivity) (ih x hx).2.2.2
    have h₂ := scale_abs (show (0 : ℝ) ≤ 2 by norm_num) (first x hx).1
    have hm := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    have he₀ := hw.nonneg x hx
    rw [retained_step hn, Xsrc]
    linarith only [hm, W_step hn he₀, mul_nonneg hw₀ he₀, he₀,
      mul_nonneg (zero_le_one.trans (W_one N (n+1))) he₀]

/-- The positive comparison at all ranks. Neither initial nor source errors are
multiplied into the boundary terms. -/
theorem descend [NeZero N] (hw : Window L s t E) (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc s t, P.Point N x B B B B)
    (hi : ∀ n : ℕ, ∀ [NeZero n], n < N → P.Point n s (E s) (E s) (E s) (E s))
    (h : ∀ n : ℕ, ∀ [NeZero n], n < N → ∀ x ∈ Icc s t, P.Rows L n x (E x))
    (n : ℕ) [inst : NeZero n] (hn : n ≤ N) :
    ∀ x ∈ Icc s t, P.Bounded N B n x (W N n * E x) := by
  revert inst
  induction hn using Nat.decreasingInduction with
  | self =>
    intro _ x hx
    have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
    have he := mul_nonneg (zero_le_one.trans (W_one N N)) (hw.nonneg x hx)
    have ht : B ≤ B + 16 * (W N N * E x) := le_add_of_nonneg_right (by positivity)
    have hb' := hb x hx
    simp only [Paths.Bounded, QH, QA, retained, Finset.Ico_self, Finset.sum_empty,
      zero_div, add_zero, div_self (show (N : ℝ) + 1 ≠ 0 by positivity),
      div_self (show (N : ℝ) * (N + 1) ≠ 0 by positivity),
      div_self (show ((N : ℝ) + 1) * (N + 2) ≠ 0 by positivity), one_mul]
    exact ⟨hb'.1.trans (le_add_of_nonneg_right he),
      fun i => (hb'.2.1 i).trans (le_add_of_nonneg_right he),
      hb'.2.2.1.trans ht, hb'.2.2.2.trans ht⟩
  | of_succ k hk ih =>
    intro _
    exact step hk hw (hi k hk) hB (h k hk) ih

def sigma (n : ℕ) := 2 * cycleConst (n+1) + ((n : ℝ)+2) * spatialConst (n+3)

def paths (L : ℕ) : Paths where
  H n _ x := normalizedPathDeficit L x.toNNReal n - cycleConst (n+1)
  A n _ i x := normalizedMarkedPathDeficit L x.toNNReal n i - cycleConst (n+2)
  K n _ x := normalizedSecondMomentPathDeficit L x.toNNReal n -
    cycleConst (n+1) - 2 * cycleConst (n+2)
  X n _ x := spatialPathDeficitCoeff L x.toNNReal n - sigma n

def Stationary (n : ℕ) :=
  let k := cycleConst
  (n : ℝ) * k (n+1) = ((n : ℝ)+2) * k (n+2) + k (n+2) ∧
  ((n : ℝ)+1) * k (n+2) = ((n : ℝ)+3) * k (n+3) + k (n+3) ∧
  ((n : ℝ)+1) * (k (n+1) + 2 * k (n+2)) =
    ((n : ℝ)+2) * (k (n+2) + 2 * k (n+3)) + 2 * k (n+3) +
      (k (n+2) + 2 * k (n+3)) + k (n+1) ∧
  ((n : ℝ)+1) * sigma n =
    ((n : ℝ)+2) * sigma (n+1) + spatialCycleConst (n+2) 1 + 2 * k (n+1)

private theorem center {f g : ℝ → ℝ} {x d A C D T m u v e : ℝ} (hx : 0 < x)
    (hf : DifferentiableAt ℝ f x) (hg : g = fun y => f y - m)
    (hr : |timeDeriv L f x + d * f x - A| ≤ u) (hc : |C - D| ≤ v)
    (hs : A - C + D = d * m + T)
    (he : u + v ≤ e) : Row L g x d T e := by
  subst g
  refine ⟨hf.sub_const _, ?_⟩
  have hd : timeDeriv L (fun y => f y - m) x = timeDeriv L f x := by
    simp only [timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hx), (hf.hasDerivAt.sub_const m).deriv]
  rw [hd]
  convert ((abs_add_le _ _).trans (add_le_add hr hc)).trans he using 2
  linarith only [hs]

def C2 (L : ℕ) (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
  normalizedCycleSum L x.toNNReal r (markVector [0, i])

def C3 (L : ℕ) (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
  normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))

def CycleBound (L N : ℕ) (x v : ℝ) :=
  ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
    (∀ i : Fin r, i ≠ 0 →
      |C2 L x r i - cycleConst r| + |spatialCycleCoeff L x.toNNReal r i - spatialCycleConst r i.val| ≤ v) ∧
    ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |C3 L x r m - (if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r)| ≤ v

private theorem card_mark (i : Fin (n+2)) :
    2 ≤ (Finset.univ.image (![0, 1, i] : Fin 3 → Fin (n+2))).card := by
  have h : (0 : Fin (n+2)) ≠ 1 := by simp
  refine le_trans (b := ({0, 1} : Finset (Fin (n+2))).card) (by simp [h]) (Finset.card_le_card ?_)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

private theorem single (i : Fin n) :
    Function.Injective (![0, 1, i.succ.succ] : Fin 3 → Fin (n+2)) := by
  intro a b h
  have h0 : (0 : Fin (n+2)) ≠ 1 := by simp
  have h1 : i.succ.succ ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  fin_cases a <;> fin_cases b <;> simp_all
  exact (Fin.succ_ne_zero _ h.symm)

/-- Path residual and size bounds before subtraction of the stationary solution. -/
def Raw (L N : ℕ) (x w u : ℝ) :=
  let H (y : ℝ) (n : ℕ) [NeZero n] := normalizedPathDeficit L y.toNNReal n
  let A (y : ℝ) (n : ℕ) [NeZero n] := normalizedMarkedPathDeficit L y.toNNReal n
  let K (y : ℝ) (n : ℕ) [NeZero n] := normalizedSecondMomentPathDeficit L y.toNNReal n
  let X (y : ℝ) (n : ℕ) [NeZero n] := spatialPathDeficitCoeff L y.toNNReal n
  ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
    let next := ((n : ℝ) + 2)
    let splitA := ((i.val : ℝ) + 2) * A x (n+1) i.succ +
      ((n : ℝ) - i.val + 1) * A x (n+1) i.castSucc
    let e := timeDeriv L (fun y => H y n) x + (n : ℝ) * H x n -
      (next * H x (n+1) + C2 L x (n+2) 1)
    let eA := timeDeriv L (fun y => A y n i) x + ((n : ℝ) + 1) * A x n i -
      (splitA + C3 L x (n+2) ![0, 1, i.succ.succ])
    let eK := timeDeriv L (fun y => K y n) x + ((n : ℝ) + 1) * K x n -
      (next * K x (n+1) + 2 * A x (n+1) (Fin.last n) + C3 L x (n+2) ![0, 1, 1] + H x n)
    let eX := timeDeriv L (fun y => X y n) x + ((n : ℝ) + 1) * X x n -
      (next * X x (n+1) + spatialCycleCoeff L x.toNNReal (n+2) 1 + 2 * H x n)
    DifferentiableAt ℝ (fun y => H y n) x ∧
    DifferentiableAt ℝ (fun y => A y n i) x ∧
    DifferentiableAt ℝ (fun y => K y n) x ∧
    DifferentiableAt ℝ (fun y => X y n) x ∧
    |H x n| + |A x n i| + |K x n| + |X x n| ≤ w ∧
    |e| + |eA| + |eK| + |eX| ≤ u

private theorem parts {a b c d u : ℝ} (h : |a| + |b| + |c| + |d| ≤ u) :
    |a| ≤ u ∧ |b| ≤ u ∧ |c| ≤ u ∧ |d| ≤ u := by
  have h₁ := abs_nonneg a
  have h₂ := abs_nonneg b
  have h₃ := abs_nonneg c
  have h₄ := abs_nonneg d
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem rows_of_raw [NeZero n] {x w u v e : ℝ} (hx : 0 < x)
    (hs : Stationary n) (hr : Raw L N x w u) (hc : CycleBound L N x v)
    (hn : n < N) (he : u + v ≤ e) : (paths L).Rows L n x e := by
  obtain ⟨hH, hA, hK, hX⟩ := hs
  obtain ⟨h₂, h₃⟩ := hc (n+2) (by omega) (by omega)
  have h₂₁ := h₂ 1 (by simp)
  have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans h₂₁
  have hx' := (le_add_of_nonneg_left (abs_nonneg _)).trans h₂₁
  have hv : (1 : Fin (n+2)).val = 1 := by simp
  rw [hv] at hx'
  have h₃₁ := h₃ _ (card_mark 1)
  have hd : ¬ Function.Injective (![0, 1, 1] : Fin 3 → Fin (n+2)) :=
    fun h => absurd (h (a₁ := 1) (a₂ := 2) rfl) (by decide)
  simp only [hd, ↓reduceIte, threeMarkConstDoubled] at h₃₁
  have h0 := hr n (by omega) 0
  have hp := parts h0.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine center hx h0.1 (m := cycleConst (n+1)) rfl hp.1 hh ?_ he
    simp only [paths, show n+1+1 = n+2 by omega]
    linarith only [hH]
  · intro i
    have hi := hr n (by omega) i
    have h₃i := h₃ _ (card_mark i.succ.succ)
    simp only [single i, ↓reduceIte, threeMarkConstDistinct] at h₃i
    refine center hx hi.2.1 (m := cycleConst (n+2)) rfl
      (parts hi.2.2.2.2.2).2.1 h₃i ?_ he
    simp only [paths, show n+1+2 = n+3 by omega]
    linarith only [hA]
  · refine center hx h0.2.2.1 (m := cycleConst (n+1) + 2 * cycleConst (n+2))
      ?_ hp.2.2.1 h₃₁ ?_ he
    · funext y
      exact sub_sub _ _ _
    · simp only [paths, show n+1+1 = n+2 by omega, show n+1+2 = n+3 by omega]
      linarith only [hK]
  · refine center hx h0.2.2.2.1 (m := sigma n) rfl hp.2.2.2 hx' ?_ he
    simp only [paths]
    linarith only [hX]

def offset (n : ℕ) :=
  |cycleConst (n+1)| + 2 * |cycleConst (n+2)| + |sigma n|

def offsetBound (N : ℕ) := ∑ n ∈ Finset.range (N+1), offset n

private theorem initial [NeZero n] {w u e : ℝ} (hr : Raw L N s w u)
    (hn : n < N) (he : w + offsetBound N ≤ e) :
    (paths L).Point n s e e e e := by
  have hoff : offset n ≤ offsetBound N := Finset.single_le_sum
    (f := offset) (fun i _ => by unfold offset; positivity) (Finset.mem_range.mpr (by omega))
  have h := (add_le_add_right hoff w).trans he
  unfold offset at h
  have h₁ := abs_nonneg (cycleConst (n+1))
  have h₂ := abs_nonneg (cycleConst (n+2))
  have h₃ := abs_nonneg (sigma n)
  obtain ⟨hH, _, hK, hX⟩ := parts (hr n (by omega) 0).2.2.2.2.1
  refine ⟨(abs_sub _ _).trans ?_, fun i => (abs_sub _ _).trans ?_,
    (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_),
    (abs_sub _ _).trans ?_⟩
  · linarith only [hH, h, h₂, h₃]
  · have hi := (parts (hr n (by omega) i).2.2.2.2.1).2.1
    linarith only [hi, h, h₁, h₂, h₃]
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hK, h, h₃]
  · linarith only [hX, h, h₁, h₂]

def OnHistory (L : ℕ) (a b : ℝ) (β : ℝ≥0) :=
  (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Icc a b

variable {βa β : ℝ≥0} {a b aStar j ν c Csrc D : ℝ}

private theorem cut (ha : OnHistory L a b βa) (hta : flowTime L βa = a)
    (hb : OnHistory L a b β) (hpos : 0 < (βa : ℝ))
    (hstart : a < aStar) (hend : aStar ≤ flowTime L β) :
    ∃ s ∈ Icc (βa : ℝ) β, flowTime L s = aStar := by
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb.1
  have hle : (βa : ℝ) ≤ β := by
    by_contra! hlt
    have h := Auxiliary269.time_mono (NNReal.coe_le_coe.mp hlt.le) (susceptibility_lt_top ha.1).ne
    linarith only [hta, hstart, hend, h]
  have hcont : ContinuousOn (flowTime L) (Icc (βa : ℝ) β) := by
    intro x hx
    have hx' := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hsub
    exact ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hpos.trans_le hx.1, hx'⟩).continuousAt.log
      (chiReal_pos hx').ne').continuousWithinAt
  exact intermediate_value_Icc hle hcont ⟨hta.le.trans hstart.le, hend⟩

def err (L : ℕ) (a j c C x : ℝ) :=
  C * j ^ c + C * Real.exp (-(flowTime L x - a) / 2) * j ^ (-C)

theorem err_mono {C x : ℝ} (hj : 0 < j) (hj' : j ≤ 1)
    (hd : 0 ≤ D) (h : D ≤ C) : err L a j c D x ≤ err L a j c C x := by
  unfold err
  have hpow := Real.rpow_le_rpow_of_exponent_ge hj hj' (neg_le_neg h)
  gcongr
  exact mul_nonneg (hd.trans h) (Real.exp_pos _).le

def total (N : ℕ) (Csrc D ν : ℝ) :=
  16 * W N 0 * (Csrc + D + offsetBound N + ν)

theorem total_le (N : ℕ) (hs : 0 ≤ Csrc) (hd : 0 ≤ D) (hν : 0 ≤ ν) :
    D ≤ total N Csrc D ν := by
  have ho : 0 ≤ offsetBound N := Finset.sum_nonneg fun i _ => by unfold offset; positivity
  exact le_trans (show D ≤ Csrc + D + offsetBound N + ν by linarith only [ho,hs,hν])
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ 16 * W N 0 by linarith only [W_one N 0]))

theorem dominate {w C x : ℝ} (hj : 0 < j) (hj' : j ≤ 1) (_hw : 0 ≤ w) (hd : 0 ≤ D)
    (h : w * D ≤ C) (h' : D ≤ C) :
    w * err L a j c D x ≤ err L a j c C x := by
  unfold err
  rw [mul_add, ← mul_assoc, ← mul_assoc w, ← mul_assoc w]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hj hj' (neg_le_neg h')
  gcongr
  exact mul_nonneg (hd.trans h') (Real.exp_pos _).le

def CycleRows (L N : ℕ) (y w u : ℝ) :=
        let c₂ (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector [0, i])
        let c₃ (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))
        let cξ (x : ℝ) (r : ℕ) [NeZero r] := spatialCycleCoeff L x.toNNReal r
        (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
          (∀ i : Fin r, i ≠ 0 →
            let split (f g : ℝ) := ((i.val : ℝ) + 1) * f + ((r : ℝ) - i.val + 1) * g
            let e := timeDeriv L (fun x => c₂ x r i) y + ((r : ℝ) - 1) * c₂ y r i -
              split (c₂ y (r + 1) i.succ) (c₂ y (r + 1) i.castSucc)
            let eξ := timeDeriv L (fun x => cξ x r i) y + (r : ℝ) * cξ y r i -
              (split (cξ y (r + 1) i.succ) (cξ y (r + 1) i.castSucc) + 2 * c₂ y r i)
            DifferentiableAt ℝ (fun x => c₂ x r i) (y : ℝ) ∧
            DifferentiableAt ℝ (fun x => cξ x r i) (y : ℝ) ∧
            |c₂ y r i| + |cξ y r i| ≤ w ∧ |e| + |eξ| ≤ u) ∧
          ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            let marks := markVector (List.ofFn m)
            let split := ∑ l : Fin r, ∑ V ∈ (Finset.univ.filter (fun z => m z = l)).powerset,
              c₃ y (r + 1) (fun z => if m z < l then (m z).castSucc
                else if l < m z then (m z).succ else if z ∈ V then l.succ else l.castSucc)
            let lower := if Function.Injective m then 0 else
              normalizedCycleSum L y.toNNReal r (fun i => if 0 < marks i then 1 else 0)
            let e := timeDeriv L (fun x => c₃ x r m) y + r * c₃ y r m - (split + lower)
            DifferentiableAt ℝ (fun x => c₃ x r m) (y : ℝ) ∧
            |c₃ y r m| ≤ w ∧ |e| ≤ u)

/-- Switch from the history indexed by intensities to a closed real interval. -/
theorem history_window {R : ℝ} (hR : 0 < R) (hj : 0 < j)
    (ha : OnHistory L a b βa) (hta : flowTime L βa = a)
    (hb : OnHistory L a b β) (hstart : a < aStar) (hend : aStar ≤ flowTime L β)
    (hpos : ∀ y, OnHistory L a b y → 0 < (y : ℝ) ∧ 0 < flowG L y) (c : ℝ) :
    ∃ s : ℝ, s ≤ β ∧ flowTime L s = aStar ∧ Window L s β (err L aStar j c R) ∧
      ∀ x ∈ Icc s β, OnHistory L a b x.toNNReal ∧ aStar ≤ flowTime L x ∧ flowTime L x ≤ flowTime L β := by
  have h₀ := (hpos βa ha).1
  obtain ⟨s, ⟨hs₀, hsβ⟩, hts⟩ := cut ha hta hb h₀ hstart hend
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb.1
  have hx₀ (x : ℝ) (hx : x ∈ Icc s β) := (h₀.trans_le hs₀).trans_le hx.1
  have hist (x : ℝ) (hx : x ∈ Icc s β) : OnHistory L a b x.toNNReal ∧ aStar ≤ flowTime L x ∧ flowTime L x ≤ flowTime L β := by
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hsub
    have hxt := Auxiliary269.flowTime_mono_real (hx₀ x hx).le hx.2 hsub
    have hsx := hts.ge.trans (Auxiliary269.flowTime_mono_real (h₀.le.trans hs₀) hx.1 hxc)
    refine ⟨⟨hxc, ?_⟩, hsx, hxt⟩
    rw [Real.coe_toNNReal _ (hx₀ x hx).le]
    exact ⟨hstart.le.trans hsx, hxt.trans hb.2.2⟩
  refine ⟨s, hsβ, hts, ?_, hist⟩
  have heq : err L aStar j c R = allowance L aStar (R * j ^ c) (R * j ^ (-R)) := by
    funext x
    unfold err allowance
    ring
  rw [heq]
  apply window_of_bounds (by positivity) (by positivity)
  intro x hx
  have hh := (hpos _ (hist x hx).1).2
  rw [Real.coe_toNNReal _ (hx₀ x hx).le] at hh
  exact ⟨hx₀ x hx, (hist x hx).1.1, hh⟩

theorem initial_scale {R O : ℝ} (hj : 0 < j) (hj' : j ≤ 1) (hs : flowTime L s = aStar)
    (hν : 0 < ν) (ho : 0 ≤ O) (hd : 0 < D) (hr : D + O + ν ≤ R) (c : ℝ) :
    D * j ^ (-ν) + O ≤ err L aStar j c R s := by
  have hR : 0 < R := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge hj hj' (neg_le_neg (show ν ≤ R by linarith))
  have hpow' : 1 ≤ j ^ (-R) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj' (by linarith)
  unfold err
  rw [hs, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ (D + O) * j ^ (-R) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hpow hd.le) (le_mul_of_one_le_right ho hpow')
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem transfer [NeZero N] (hν : 0 < ν) (hs : 0 < Csrc) (hd : 0 < D)
    (stat : ∀ n, 1 ≤ n → Stationary n) (hj : 0 < j) (hj' : j ≤ 1)
    (ha : OnHistory L a b βa) (hta : flowTime L βa = a)
    (hb : OnHistory L a b β) (hstart : a < aStar) (hend : aStar ≤ flowTime L β)
    (hpos : ∀ y, OnHistory L a b y → 0 < (y : ℝ) ∧ 0 < flowG L y)
    (hdata : ∀ y, OnHistory L a b y → aStar ≤ flowTime L y →
      Raw L N y (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧ CycleBound L N y (err L aStar j c D y))
    (hB : 0 ≤ B)
    (hbd : ∀ y, OnHistory L a b y → aStar ≤ flowTime L y → flowTime L y ≤ flowTime L β →
      ∀ i : Fin N, max (max |(paths L).H N y| |(paths L).A N i y|)
        (max |(paths L).K N y| |(paths L).X N y|) ≤ B)
    (n : ℕ) [NeZero n] (hn : n ≤ N) :
    let e := err L aStar j c (total N Csrc D ν) β
    (paths L).Point n β (QH N n * B + e) (QA N n * B + e)
      (retained N B (Ksrc N B) n + e) (retained N B (Xsrc N B) n + e) := by
  have ho : 0 ≤ offsetBound N := Finset.sum_nonneg fun i _ => by unfold offset; positivity
  let R := Csrc + D + offsetBound N + ν
  have hR : 0 < R := by unfold R; positivity
  let E := err L aStar j c R
  obtain ⟨s, hsβ, hts, hw, hist⟩ := history_window hR hj ha hta hb hstart hend hpos c
  have hi := initial_scale (R := R) hj hj' hts hν ho hs
    (by unfold R; linarith only [hd]) c
  have data (x : ℝ) (hx : x ∈ Icc s β) :
      Raw L N x (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧ CycleBound L N x (err L aStar j c D x) := by
    have hh := hdata _ (hist x hx).1
    rwa [Real.coe_toNNReal _ (hw.pos x hx).le, imp_iff_right (hist x hx).2.1] at hh
  have hr (x : ℝ) : Csrc * j ^ c + err L aStar j c D x ≤ E x := by
    unfold E err
    rw [← add_assoc, ← add_mul]
    have hR' : Csrc + D ≤ R := by unfold R; linarith only [hν,ho]
    have hDR := (le_add_of_nonneg_left hs.le).trans hR'
    have hpow := Real.rpow_le_rpow_of_exponent_ge hj hj' (neg_le_neg hDR)
    gcongr
  have htop (x : ℝ) (hx : x ∈ Icc s β) : (paths L).Point N x B B B B := by
    obtain ⟨hx', ht₁, ht₂⟩ := hist x hx
    have ht := hbd _ hx'
    rw [Real.coe_toNNReal _ (hw.pos x hx).le] at ht
    have hh := ht ht₁ ht₂
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hh 0)
    exact ⟨(max_le_iff.mp h₁).1, fun i => (max_le_iff.mp (max_le_iff.mp (hh i)).1).2,
      max_le_iff.mp h₂⟩
  have h := descend hw hB htop
    (fun _ _ hm => initial (data s ⟨le_rfl, hsβ⟩).1 hm hi)
    (fun m _ hm x hx => rows_of_raw (hw.pos x hx) (stat m (NeZero.pos m))
      (data x hx).1 (data x hx).2 hm (hr x)) n hn β ⟨hsβ, le_rfl⟩
  have hW : W N n ≤ W N 0 := pow_le_pow_right₀
    (by linarith only [Nat.cast_nonneg (α := ℝ) N]) (by omega : N-n ≤ N-0)
  have hR' : R ≤ total N Csrc D ν := le_mul_of_one_le_left hR.le
    (show 1 ≤ 16 * W N 0 by linarith only [W_one N 0])
  have hm : 16 * (W N n * E β) ≤ err L aStar j c (total N Csrc D ν) β := by
    rw [← mul_assoc]
    have hw₀ := zero_le_one.trans (W_one N n)
    exact dominate hj hj' (by positivity) hR.le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) hR.le) hR'
  have hm' := (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans (W_one N n))
    (hw.nonneg β ⟨hsβ, le_rfl⟩)) (by norm_num : (1 : ℝ) ≤ 16)).trans hm
  exact ⟨h.1.trans (add_le_add_right hm' _), fun i => (h.2.1 i).trans (add_le_add_right hm' _),
    h.2.2.1.trans (add_le_add_right hm _), h.2.2.2.trans (add_le_add_right hm _)⟩

/-- The coefficient estimate is uniform over both rank ranges. -/
theorem rate_bound {r : ℕ} {x C₀ C : ℝ}
    (hr : r ≤ N + 3) (hj : 0 < j) (hC : ((N : ℝ) + 3) * C₀ ≤ C)
    (h : |gRate L x| + |vRate L x| + |uRate L x| +
      |timeDeriv L (flowLambda L) x / flowLambda L x| ≤ C₀ * j) :
    |(r : ℝ) * gRate L x + timeDeriv L (flowLambda L) x / flowLambda L x| +
      |vRate L x| + |uRate L x| ≤ C * j := by
  have hr' : (r : ℝ) ≤ (N : ℝ) + 3 := by exact_mod_cast hr
  have hn : 1 ≤ (N : ℝ) + 3 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have he := (mul_le_mul_of_nonneg_left h (zero_le_one.trans hn)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC hj.le : _ ≤ C * j)
  have hg := scale_abs (Nat.cast_nonneg (α := ℝ) r) (le_refl |gRate L x|)
  have hm := hg.trans (mul_le_mul_of_nonneg_right hr' (abs_nonneg _))
  linarith only [he, hm, le_mul_of_one_le_left (abs_nonneg (vRate L x)) hn,
    le_mul_of_one_le_left (abs_nonneg (uRate L x)) hn,
    le_mul_of_one_le_left (abs_nonneg (timeDeriv L (flowLambda L) x / flowLambda L x)) hn,
    abs_add_le ((r : ℝ) * gRate L x) (timeDeriv L (flowLambda L) x / flowLambda L x)]

private theorem perturb {x y r u v f g a b : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ a)
    (hf : |f| ≤ b) (hg : |g| ≤ b) (h : y = x + u*f - v*g) (he : |y| ≤ r) :
    |x| ≤ r + 2 * a * b := by
  have ha := (abs_nonneg _).trans hu
  have h₁ : |u*f| ≤ a*b := by rw [abs_mul]; gcongr
  have h₂ : |v*g| ≤ a*b := by rw [abs_mul]; gcongr
  rw [abs_le] at he h₁ h₂ ⊢
  constructor <;> linarith only [he,h,h₁,h₂]

/-- Absorb the four coefficient changes in the positive power of j.
The variables e through eX are the residuals with the integer damping rates. -/
theorem absorb {e eA eK eX h A K X θ v u C d : ℝ}
    (hj : 0 < j) (hj' : j ≤ 1) (hC : 0 < C) (hD : 0 < D)
    (hr : |θ| + |v| + |u| ≤ C * j)
    (hp : |h| + |A| + |K| + |X| ≤ D * j ^ (-ν))
    (herr : |e + θ*h| + |eA + (θ+v)*A| +
      |eK + (θ+v)*K - (v/3)*h| + |eX + (θ+u)*X - 2*u*h| ≤ D * j ^ d) :
    |e| + |eA| + |eK| + |eX| ≤ (4*D + 16*C*D) * j ^ min d (1-ν) := by
  have h₀ := abs_nonneg θ
  have h₁ := abs_nonneg v
  have h₂ := abs_nonneg u
  have ht : |θ| ≤ 2 * (C*j) := by linarith only [hr,h₀,h₁,h₂]
  have ht' : |θ+v| ≤ 2 * (C*j) := by linarith only [abs_add_le θ v,hr,h₀,h₁,h₂]
  have ht'' : |θ+u| ≤ 2 * (C*j) := by linarith only [abs_add_le θ u,hr,h₀,h₁,h₂]
  have hv : |v/3| ≤ 2 * (C*j) := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [hr,h₀,h₁,h₂]
  have hu : |2*u| ≤ 2 * (C*j) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hr,h₀,h₁,h₂]
  have hz : |(0 : ℝ)| ≤ 2 * (C*j) := by rw [abs_zero]; positivity
  obtain ⟨hh,ha,hk,hx⟩ := parts hp
  obtain ⟨eh,ea,ek,ex⟩ := parts herr
  have heh := perturb ht hz hh hh (x := e) (by ring) eh
  have hea := perturb ht' hz ha hh (x := eA) (by ring) ea
  have hek := perturb ht' hv hk hh (x := eK) rfl ek
  have hex := perturb ht'' hu hx hh (x := eX) rfl ex
  have hpow := Real.rpow_le_rpow_of_exponent_ge hj hj' (min_le_left d (1-ν))
  have hpow' := Real.rpow_le_rpow_of_exponent_ge hj hj' (min_le_right d (1-ν))
  rw [Real.rpow_sub hj, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hj.le] at hpow'
  linarith only [heh, hea, hek, hex, mul_le_mul_of_nonneg_left hpow hD.le,
    mul_le_mul_of_nonneg_left hpow' (mul_pos hC hD).le]

variable {r : ℕ}
def marked (r : ℕ) (p : Prop) [Decidable p] :=
  if p then threeMarkConstDistinct r else threeMarkConstDoubled r

def target (m : Fin 3 → Fin r) := marked r (Function.Injective m)

def CX (L : ℕ) (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) := spatialCycleCoeff L x.toNNReal r i

def Lower (L : ℕ) (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
  if Function.Injective m then 0 else normalizedCycleSum L x.toNNReal r
    (fun i => if 0 < markVector (List.ofFn m) i then 1 else 0)

def Two (L r : ℕ) [NeZero r] (x e : ℝ) :=
  ∀ i : Fin r, i ≠ 0 → |C2 L x r i - cycleConst r| ≤ e

def AtRank (L r : ℕ) [NeZero r] (x p q : ℝ) :=
  Two L r x p ∧
  (∀ i : Fin r, i ≠ 0 → |CX L x r i - spatialCycleConst r i.val| ≤ q) ∧
  (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card → |C3 L x r m - target m| ≤ q)

def cycleW (N r : ℕ) : ℝ := (64 * ((N : ℝ)+4)) ^ (N+3-r)

theorem cycleW_one (N r : ℕ) : 1 ≤ cycleW N r :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N])

def cycleOffset (r : ℕ) := |cycleConst r| + (∑ i : Fin r, |spatialCycleConst r i.val|) +
  |threeMarkConstDistinct r| + |threeMarkConstDoubled r|

def cycleCap (N : ℕ) := ∑ r ∈ Finset.range (N+4), cycleOffset r

theorem cycleCap_nonneg (N : ℕ) : 0 ≤ cycleCap N :=
  Finset.sum_nonneg fun r _ => by unfold cycleOffset; positivity

theorem first_rank_bounds {r : ℕ} [NeZero r] {x w u e : ℝ} (h : CycleRows L N x w u)
    (hr : 2 ≤ r) (hr' : r ≤ N+3) (he : w + cycleCap N ≤ e) : AtRank L r x e e := by
  have hh := (add_le_add_right (Finset.single_le_sum (f := cycleOffset)
    (fun _ _ => by unfold cycleOffset; positivity) (Finset.mem_range.mpr (by omega : r < N+4))) w).trans he
  unfold cycleOffset at hh
  have hk := abs_nonneg (cycleConst r)
  have hs : 0 ≤ ∑ i : Fin r, |spatialCycleConst r i.val| := by positivity
  have hd := abs_nonneg (threeMarkConstDistinct r)
  have hd' := abs_nonneg (threeMarkConstDoubled r)
  obtain ⟨hp,ht⟩ := h r hr hr'
  refine ⟨fun i hi => (abs_sub _ _).trans ?_, fun i hi => (abs_sub _ _).trans ?_,
    fun m hm => (abs_sub _ _).trans ?_⟩
  · have h2 := (le_add_of_nonneg_right (abs_nonneg _)).trans (hp i hi).2.2.1
    unfold C2
    linarith only [h2,hh,hs,hd,hd']
  · have hx := (le_add_of_nonneg_left (abs_nonneg _)).trans (hp i hi).2.2.1
    have hxi := Finset.single_le_sum (f := fun j : Fin r => |spatialCycleConst r j.val|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    unfold CX
    linarith only [hx,hxi,hh,hk,hd,hd']
  · unfold target marked C3
    split <;> linarith only [(ht m hm).2.1,hh,hk,hs,hd,hd']

theorem cycleRows_mono {x w u e : ℝ} (h : CycleRows L N x w u)
    (he : u ≤ e) : CycleRows L N x w e := by
  intro r inst hr hr'
  obtain ⟨hp,ht⟩ := h r hr hr'
  constructor
  · intro i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp i hi
    exact ⟨h₁,h₂,h₃,h₄.trans he⟩
  · intro m hm
    obtain ⟨h₁,h₂,h₃⟩ := ht m hm
    exact ⟨h₁,h₂,h₃.trans he⟩

end

end Z6.Auxiliary2843
