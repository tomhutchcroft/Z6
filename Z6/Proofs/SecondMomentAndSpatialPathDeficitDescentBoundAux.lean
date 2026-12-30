module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.EntryItems
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! # Positive comparison for the path hierarchy -/

@[expose] public section

open MeasureTheory Set Classical
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary657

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

private theorem compare {f : ℝ → ℝ} {d B W : ℝ} (hw : Window L s t E)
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
theorem descend_with_boundary_error [NeZero N] (hw : Window L s t E) (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc s t, P.Point N x (B + E x) (B + E x) (B + E x) (B + E x))
    (hi : ∀ n : ℕ, ∀ [NeZero n], n < N → P.Point n s (E s) (E s) (E s) (E s))
    (h : ∀ n : ℕ, ∀ [NeZero n], n < N → ∀ x ∈ Icc s t, P.Rows L n x (E x))
    (n : ℕ) [inst : NeZero n] (hn : n ≤ N) :
    ∀ x ∈ Icc s t, P.Bounded N B n x (W N n * E x) := by
  revert inst
  induction hn using Nat.decreasingInduction with
  | self =>
    intro _ x hx
    have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
    have he := le_mul_of_one_le_left (hw.nonneg x hx) (W_one N N)
    have ht : B + E x ≤ B + 16 * (W N N * E x) :=
      add_le_add_right (he.trans (le_mul_of_one_le_left ((hw.nonneg x hx).trans he) (by norm_num : (1:ℝ) ≤ 16))) _
    have hb' := hb x hx
    simp only [Paths.Bounded, QH, QA, retained, Finset.Ico_self, Finset.sum_empty,
      zero_div, add_zero, div_self (show (N : ℝ) + 1 ≠ 0 by positivity),
      div_self (show (N : ℝ) * (N + 1) ≠ 0 by positivity),
      div_self (show ((N : ℝ) + 1) * (N + 2) ≠ 0 by positivity), one_mul]
    exact ⟨hb'.1.trans (add_le_add_right he _),
      fun i => (hb'.2.1 i).trans (add_le_add_right he _),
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

abbrev pathH (L n : ℕ) [NeZero n] (x : ℝ) := normalizedPathDeficit L x.toNNReal n
abbrev pathA (L n : ℕ) [NeZero n] (i : Fin n) (x : ℝ) := normalizedMarkedPathDeficit L x.toNNReal n i
abbrev pathK (L n : ℕ) [NeZero n] (x : ℝ) := normalizedSecondMomentPathDeficit L x.toNNReal n
abbrev pathX (L n : ℕ) [NeZero n] (x : ℝ) := spatialPathDeficitCoeff L x.toNNReal n

def Uncentered (L n : ℕ) [NeZero n] (x e : ℝ) : Prop :=
  Row L (pathH L n) x n (((n : ℝ) + 2) * pathH L (n+1) x + cycleConst (n+2)) e ∧
  (∀ i : Fin n, Row L (pathA L n i) x ((n : ℝ) + 1)
    (((i.val : ℝ) + 2) * pathA L (n+1) i.succ x +
      ((n : ℝ) - i.val + 1) * pathA L (n+1) i.castSucc x + threeMarkConstDistinct (n+2)) e) ∧
  Row L (pathK L n) x ((n : ℝ) + 1)
    (((n : ℝ) + 2) * pathK L (n+1) x + 2 * pathA L (n+1) (Fin.last n) x +
      threeMarkConstDoubled (n+2) + pathH L n x) e ∧
  Row L (pathX L n) x ((n : ℝ) + 1)
    (((n : ℝ) + 2) * pathX L (n+1) x + spatialCycleConst (n+2) 1 + 2 * pathH L n x) e

theorem center_rows [NeZero n] {x e : ℝ} (hx : 0 < x) (hs : Stationary n)
    (h : Uncentered L n x e) : (paths L).Rows L n x e := by
  obtain ⟨hsH, hsA, hsK, hsX⟩ := hs
  obtain ⟨hH, hA, hK, hX⟩ := h
  have centerRow {f g : ℝ → ℝ} {d A T m : ℝ} (h : Row L f x d A e)
      (hg : g = fun y => f y - m) (hs : A = d * m + T) : Row L g x d T e :=
    center hx h.1 hg h.2 (C := 0) (D := 0) (v := 0) (by simp)
      (by simpa using hs) (by simp)
  refine ⟨centerRow hH (m := cycleConst (n+1)) rfl ?_, ?_, ?_, ?_⟩
  · dsimp [paths]
    linarith only [hsH]
  · intro i
    refine centerRow (hA i) (m := cycleConst (n+2)) rfl ?_
    dsimp [paths, threeMarkConstDistinct]
    linarith only [hsA]
  · refine centerRow hK (m := cycleConst (n+1) + 2 * cycleConst (n+2)) ?_ ?_
    · funext y
      exact sub_sub _ _ _
    · dsimp [paths, threeMarkConstDoubled]
      linarith only [hsK]
  · refine centerRow hX (m := sigma n) rfl ?_
    dsimp [paths]
    linarith only [hsX]

theorem rows_mono [NeZero n] {x e e' : ℝ} (h : (paths L).Rows L n x e)
    (hle : e ≤ e') : (paths L).Rows L n x e' :=
  ⟨⟨h.1.1, h.1.2.trans hle⟩, fun i => ⟨(h.2.1 i).1, (h.2.1 i).2.trans hle⟩,
    ⟨h.2.2.1.1, h.2.2.1.2.trans hle⟩, ⟨h.2.2.2.1, h.2.2.2.2.trans hle⟩⟩

private theorem absorb_row {w a θ f B c k η g j ce C : ℝ}
    (hj : 0 < j) (hj₁ : j ≤ 1) (hC : 0 < C)
    (hθ : |θ| ≤ C * j) (hη : |η| ≤ 2 * C * j)
    (hf : |f| ≤ C * j ^ (-(1 / 2 : ℝ))) (hg : |g| ≤ C * j ^ (-(1 / 2 : ℝ)))
    (hck : |c-k| ≤ C * j ^ ce)
    (he : |w + (a+θ)*f - (B+c+η*g)| ≤ C * j ^ ce) :
    |w + a*f - (B+k)| ≤ (2*C + 4*C^2) * j ^ min ce (1 / 2) := by
  have hm₁ := Real.rpow_le_rpow_of_exponent_ge hj hj₁ (min_le_left ce (1 / 2))
  have hm₂ := Real.rpow_le_rpow_of_exponent_ge hj hj₁ (min_le_right ce (1 / 2))
  have hjC : 0 ≤ C*j := by positivity
  have hmul (u v : ℝ) (hu : |u| ≤ 2*C*j) (hv : |v| ≤ C * j ^ (-(1 / 2 : ℝ))) :
      |u*v| ≤ 2*C^2 * j ^ min ce (1 / 2) := by
    calc
      |u*v| ≤ (2*C*j) * (C * j ^ (-(1 / 2 : ℝ))) := by rw [abs_mul]; gcongr
      _ = 2*C^2 * j ^ (1 / 2 : ℝ) := by
        rw [show (2*C*j) * (C*j^(-(1 / 2 : ℝ))) = 2*C^2 * (j^(1:ℝ) * j^(-(1 / 2 : ℝ))) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hj]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hm₂ (by positivity)
  calc
    |w + a*f - (B+k)| =
        |((w + (a+θ)*f - (B+c+η*g)) - θ*f) + ((c-k) + η*g)| := by
      congr 1
      ring
    _ ≤ (C*j^ce + 2*C^2*j^min ce (1/2)) + (C*j^ce + 2*C^2*j^min ce (1/2)) :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add he (hmul θ f (hθ.trans (by linarith)) hf)))
        ((abs_add_le _ _).trans (add_le_add hck (hmul η g hη hg))))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hm₁ hC.le]

private theorem mark_count (i : Fin (n+2)) :
    2 ≤ (Finset.univ.image (![0, 1, i] : Fin 3 → Fin (n+2))).card := by
  have h : (0 : Fin (n+2)) ≠ 1 := by simp
  refine le_trans (b := ({0, 1} : Finset (Fin (n+2))).card) (by simp [h]) (Finset.card_le_card ?_)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

private theorem mark_distinct (i : Fin n) :
    Function.Injective (![0, 1, i.succ.succ] : Fin 3 → Fin (n+2)) := by
  intro a b h
  have h0 : (0 : Fin (n+2)) ≠ 1 := by simp
  have h1 : i.succ.succ ≠ 1 := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  fin_cases a <;> fin_cases b <;> simp_all
  exact (Fin.succ_ne_zero _ h.symm)

-- H5 takes the normalizing moments at the real intensity before conversion.
private abbrev earlyA (L n : ℕ) [NeZero n] (i : Fin n) (x : ℝ) :=
  markedPathDeficit L x.toNNReal n i / (cycleUnitU L x.toNNReal (n+1) * zetaReal L x)

private abbrev earlyK (L n : ℕ) [NeZero n] (x : ℝ) :=
  secondMomentPathDeficit L x.toNNReal n / (cycleUnitU L x.toNNReal (n+1) * zetaReal L x)

private abbrev earlyX (L n : ℕ) [NeZero n] (x : ℝ) :=
  -(Laplacian.laplacian (phasedPathDeficit L x.toNNReal n) 0).re /
    (cycleUnitU L x.toNNReal (n+1) * xiSqReal L x)

private theorem early_eq {L n : ℕ} [NeZero n] {x : ℝ} (hx : 0 < x) :
    (∀ i, pathA L n i =ᶠ[𝓝 x] earlyA L n i) ∧
    pathK L n =ᶠ[𝓝 x] earlyK L n ∧ pathX L n =ᶠ[𝓝 x] earlyX L n := by
  have hy := Ici_mem_nhds hx
  refine ⟨fun i => ?_, ?_, ?_⟩ <;>
    filter_upwards [hy] with y hy <;>
    have he : (y.toNNReal : ℝ) = y := Real.coe_toNNReal y hy <;>
    simp only [pathA, pathK, pathX, normalizedMarkedPathDeficit,
      normalizedSecondMomentPathDeficit, spatialPathDeficitCoeff, earlyA, earlyK, earlyX, he]

private theorem time_congr {f g : ℝ → ℝ} {x : ℝ} (hf : f =ᶠ[𝓝 x] g) :
    timeDeriv L f x = timeDeriv L g x := by
  simp only [timeDeriv, hf.derivWithin_eq_of_nhds]

theorem early_rows [NeZero n] {Cb ce C : ℝ} {β : ℝ≥0}
    (hβ : 0 < (β : ℝ)) (hC : 0 < C) (hj : 0 < entryJ L) (hj₁ : entryJ L ≤ 1)
    (h : F20b.EarlyLossSystem Cb (N+3) (1/2) ce 1 C L β)
    (hc : F20b.EarlyCycleSystem (N+3) (1/2) ce 1 C L β) (hn : n < N) :
    Uncentered L n β ((2*C + 4*C^2) * entryJ L ^ min ce (1/2)) := by
  let j := entryJ L
  have hb : (β : ℝ).toNNReal = β := by simp
  obtain ⟨hAeq, hKeq, hXeq⟩ := early_eq (L := L) (n := n) hβ
  obtain ⟨hAeq', hKeq', hXeq'⟩ := early_eq (L := L) (n := n+1) hβ
  let θ := ((n : ℝ)+1) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β
  let v := vRate L β
  let u := uRate L β
  let c₂ := normalizedCycleSum L β (n+2) (markVector [0, 1])
  let c₃ (i : Fin (n+2)) := normalizedCycleSum L β (n+2) (markVector [0, 1, i])
  let cx := spatialCycleCoeff L β (n+2) 1
  obtain ⟨_, _, h₂, h₃⟩ := hc.2 (n+2) (by omega) (by omega)
  have ht₂ : |c₂ - cycleConst (n+2)| + |cx - spatialCycleConst (n+2) 1| ≤ C*j^ce := by
    simpa using (h₂ 1 (by simp)).2.2.2.2.2.1
  have ht₃ (i : Fin (n+2)) :
      |c₃ i - (if Function.Injective (![0, 1, i] : Fin 3 → Fin (n+2))
        then threeMarkConstDistinct (n+2) else threeMarkConstDoubled (n+2))| ≤ C*j^ce := by
    have hmarks : List.ofFn (![0, 1, i] : Fin 3 → Fin (n+2)) = [0, 1, i] := rfl
    simpa only [hb, hmarks] using (h₃ _ (mark_count i)).2.2.2.2
  have hnond : ¬Function.Injective (![0, 1, 1] : Fin 3 → Fin (n+2)) :=
    fun hi => absurd (hi (a₁ := 1) (a₂ := 2) rfl) (by decide)
  have h₃K : |c₃ 1 - threeMarkConstDoubled (n+2)| ≤ C*j^ce := by simpa [hnond] using ht₃ 1
  have h₃A (i : Fin n) : |c₃ i.succ.succ - threeMarkConstDistinct (n+2)| ≤ C*j^ce := by
    simpa [mark_distinct i] using ht₃ i.succ.succ
  have hg (i : Fin n) := (h n (by omega)).2.2.2.2.2.2 i
  obtain ⟨hrRaw, hdH, hdK, hdX, _, _, _⟩ := h n (by omega)
  have hr : |θ| + |v| + |u| ≤ C*j := by
    simpa only [θ, v, u, j, Nat.cast_add, Nat.cast_one] using hrRaw
  have θv := (abs_add_le θ v).trans (show |θ| + |v| ≤ C*j by linarith only [hr, abs_nonneg u])
  have θu := (abs_add_le θ u).trans (show |θ| + |u| ≤ C*j by linarith only [hr, abs_nonneg v])
  have hθ : |θ| ≤ C*j := by linarith only [hr, abs_nonneg v, abs_nonneg u]
  have hv : |v/3| ≤ 2*C*j := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [hr, abs_nonneg θ, abs_nonneg v, abs_nonneg u]
  have h2u : |2*u| ≤ 2*C*j := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hr, abs_nonneg θ, abs_nonneg v]
  have data (i : Fin n) :
      |pathH L n β| ≤ C*j^(-(1/2:ℝ)) ∧ |pathA L n i β| ≤ C*j^(-(1/2:ℝ)) ∧
      |pathK L n β| ≤ C*j^(-(1/2:ℝ)) ∧ |pathX L n β| ≤ C*j^(-(1/2:ℝ)) := by
    obtain ⟨hH, hK, hX, hA, hm, _⟩ := (hg i).2.2
    change 0 ≤ pathH L n β at hH
    change 0 ≤ earlyK L n β at hK
    change 0 ≤ earlyX L n β at hX
    change 0 ≤ earlyA L n i β at hA
    change max (max (pathH L n β) (earlyK L n β)) (max (earlyX L n β) (earlyA L n i β))
      ≤ C*j^(-(1/2:ℝ)) at hm
    rw [← hKeq.eq_of_nhds] at hK hm
    rw [← hXeq.eq_of_nhds] at hX hm
    rw [← (hAeq i).eq_of_nhds] at hA hm
    simp only [max_le_iff] at hm
    exact ⟨by simpa only [abs_of_nonneg hH] using hm.1.1,
      by simpa only [abs_of_nonneg hA] using hm.2.2,
      by simpa only [abs_of_nonneg hK] using hm.1.2,
      by simpa only [abs_of_nonneg hX] using hm.2.1⟩
  have herr (i : Fin n) := (hg i).2.1
  have residual (i : Fin n) :
      |timeDeriv L (pathH L n) β + ((n:ℝ)+θ)*pathH L n β - (((n:ℝ)+2)*pathH L (n+1) β+c₂)| +
      |timeDeriv L (pathA L n i) β + ((n:ℝ)+1+(θ+v))*pathA L n i β -
        (((i.val:ℝ)+2)*pathA L (n+1) i.succ β+((n:ℝ)-i.val+1)*pathA L (n+1) i.castSucc β+c₃ i.succ.succ)| +
      |timeDeriv L (pathK L n) β + ((n:ℝ)+1+(θ+v))*pathK L n β -
        (((n:ℝ)+2)*pathK L (n+1) β+2*pathA L (n+1) (Fin.last n) β+c₃ 1+(1+v/3)*pathH L n β)| +
      |timeDeriv L (pathX L n) β + ((n:ℝ)+1+(θ+u))*pathX L n β -
        (((n:ℝ)+2)*pathX L (n+1) β+cx+2*(1+u)*pathH L n β)| ≤ C*j^ce := by
    have h' := herr i
    change
      |timeDeriv L (pathH L n) β + ((n:ℝ)+(↑(n+1 : ℕ)*gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β))*pathH L n β -
          ((↑(n+2 : ℕ):ℝ)*pathH L (n+1) β+c₂)| +
      |timeDeriv L (earlyA L n i) β +
          ((n:ℝ)+(↑(n+1 : ℕ)*gRate L β+timeDeriv L (flowLambda L) β / flowLambda L β)+1+v) *
          earlyA L n i β -
          (((i.val:ℝ)+2)*earlyA L (n+1) i.succ β+((n:ℝ)-i.val+1)*earlyA L (n+1) i.castSucc β+c₃ i.succ.succ)| +
      |timeDeriv L (earlyK L n) β +
          ((n:ℝ)+(↑(n+1 : ℕ)*gRate L β+timeDeriv L (flowLambda L) β / flowLambda L β)+1+v) *
          earlyK L n β -
          ((↑(n+2 : ℕ):ℝ)*earlyK L (n+1) β+2*earlyA L (n+1) (Fin.last n) β+c₃ 1+(1+v/3)*pathH L n β)| +
      |timeDeriv L (earlyX L n) β +
          ((n:ℝ)+(↑(n+1 : ℕ)*gRate L β+timeDeriv L (flowLambda L) β / flowLambda L β)+1+u) *
          earlyX L n β -
          ((↑(n+2 : ℕ):ℝ)*earlyX L (n+1) β+cx+2*(1+u)*pathH L n β)| ≤ C*j^ce at h'
    simp only [← time_congr (hAeq i), ← time_congr hKeq, ← time_congr hXeq,
      ← (hAeq i).eq_of_nhds, ← hKeq.eq_of_nhds, ← hXeq.eq_of_nhds, ← (hAeq' i.succ).eq_of_nhds,
      ← (hAeq' i.castSucc).eq_of_nhds, ← (hAeq' (Fin.last n)).eq_of_nhds,
      ← hKeq'.eq_of_nhds, ← hXeq'.eq_of_nhds, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h'
    have hh : ((n:ℝ)+1)*gRate L β+timeDeriv L (flowLambda L) β / flowLambda L β = θ := rfl
    have hd (a : ℝ) : (n:ℝ)+θ+1+a = (n:ℝ)+1+(θ+a) := by ring
    simpa only [hh, hd] using h'
  have zeroCoeff : |(0:ℝ)| ≤ 2*C*j := by simp; positivity
  have hH (i : Fin n) := (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (residual i)))
  have hA (i : Fin n) := (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (residual i)))
  have hK (i : Fin n) := (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (residual i))
  have hX (i : Fin n) := (le_add_of_nonneg_left
    (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))).trans (residual i)
  have da (i : Fin n) : DifferentiableAt ℝ (earlyA L n i) β := (hg i).1
  change DifferentiableAt ℝ (earlyK L n) β at hdK
  change DifferentiableAt ℝ (earlyX L n) β at hdX
  refine ⟨⟨hdH, ?_⟩, fun i => ⟨(da i).congr_of_eventuallyEq (hAeq i), ?_⟩,
    ⟨hdK.congr_of_eventuallyEq hKeq, ?_⟩, ⟨hdX.congr_of_eventuallyEq hXeq, ?_⟩⟩
  · exact absorb_row hj hj₁ hC hθ zeroCoeff (data 0).1 (data 0).1
      ((le_add_of_nonneg_right (abs_nonneg _)).trans ht₂) (by simpa using hH 0)
  · exact absorb_row hj hj₁ hC θv zeroCoeff (data i).2.1 (data i).1 (h₃A i)
      (by simpa using hA i)
  · let B := ((n:ℝ)+2)*pathK L (n+1) β + 2*pathA L (n+1) (Fin.last n) β + pathH L n β
    have ha := absorb_row (B := B) (w := timeDeriv L (pathK L n) β) (a := (n:ℝ)+1)
      hj hj₁ hC θv hv (data 0).2.2.1 (data 0).1 h₃K (by
        convert hK 0 using 2
        congr 1
        dsimp [B]
        ring)
    convert ha using 2
    congr 1
    dsimp [B]
    ring
  · let B := ((n:ℝ)+2)*pathX L (n+1) β + 2*pathH L n β
    have ha := absorb_row (B := B) (w := timeDeriv L (pathX L n) β) (a := (n:ℝ)+1)
      hj hj₁ hC θu h2u (data 0).2.2.2 (data 0).1
      ((le_add_of_nonneg_left (abs_nonneg _)).trans ht₂) (by
        convert hX 0 using 2
        congr 1
        dsimp [B]
        ring)
    convert ha using 2
    congr 1
    dsimp [B]
    ring

def envelope (L : ℕ) (s d P Q x : ℝ) :=
  P * flowLambda L x ^ d + Real.exp (-(flowTime L x - flowTime L s) / 2) * Q

theorem envelope_window {d P Q : ℝ} (hL : 1 ≤ L) (hs : 0 < s)
    (ht : ENNReal.ofReal t < criticalIntensity L)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hl : ∀ x ∈ Icc s t, 0 < flowLambda L x ∧ flowLambda L x ≤ 1/22 ∧
      |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21/2| ≤ (1e-5 : ℝ)) :
    Window L s t (envelope L s d P Q) := by
  have hpos (x : ℝ) (hx : x ∈ Icc s t) := hs.trans_le hx.1
  have hsub (x : ℝ) (hx : x ∈ Icc s t) :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht
  have speed (x : ℝ) (hx : x ∈ Icc s t) : 0 < deriv (flowTime L) x := by
    rw [Auxiliary774.deriv_flowTime (hpos x hx) (hsub x hx)]
    exact mul_pos (Auxiliary774.flowG_pos' hL (hpos x hx).le (hsub x hx)) (chiReal_pos (hsub x hx))
  refine ⟨hpos, speed, fun x hx => ?_, ?_⟩
  · have := (hl x hx).1
    unfold envelope
    positivity
  intro x hx
  obtain ⟨hl₀, hl₁, hr⟩ := hl x hx
  let z := flowLambda L x
  let r := timeDeriv L (flowLambda L) x
  have h₂ : 0 < z ^ 2 := by positivity
  have hr₁ : r / z^2 ≤ -10 := by linarith only [(abs_le.mp hr).2]
  have hr₂ : -11 ≤ r / z^2 := by linarith only [(abs_le.mp hr).1]
  have hneg : r < 0 := ((div_le_iff₀ h₂).mp hr₁).trans_lt (mul_neg_of_neg_of_pos (by norm_num) h₂)
  have hr' : -11 * z^2 ≤ r := (le_div_iff₀ h₂).mp hr₂
  have hs' := speed x hx
  have hc := (differentiableAt_of_deriv_ne_zero hs'.ne').hasDerivAt
  have heq : deriv (flowLambda L) x = r * deriv (flowTime L) x := by
    dsimp [r]
    simp only [timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds (hpos x hx)),
      div_mul_cancel₀ _ hs'.ne']
  have hf : HasDerivAt (flowLambda L) (r * deriv (flowTime L) x) x := by
    rw [← heq]
    apply (differentiableAt_of_deriv_ne_zero _).hasDerivAt
    rw [heq]
    exact (mul_neg_of_neg_of_pos hneg hs').ne
  let q := Real.exp (-(flowTime L x - flowTime L s) / 2) * Q
  let w := r * d * z ^ (d - 1)
  refine ⟨P * w - q / 2, ?_, ?_⟩
  · convert ((hf.rpow_const (Or.inl hl₀.ne')).const_mul P).add
      ((((hc.sub_const (flowTime L s)).neg).div_const 2).exp.mul_const Q) using 1
    · rfl
    · dsimp [w, z, q]
      ring
  · have hm : (-11 * z^2) * d * z^(d-1) ≤ w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' hd.le) (by positivity)
    have hle : 11 * z * d ≤ 1 / 2 := by
      have hm' := mul_le_mul_of_nonneg_left hd₁ (show 0 ≤ 11*z by positivity)
      linarith only [hm', hl₁]
    have hz : (-11 * z^2) * d * z^(d-1) = -(11*z*d) * z^d := by
      rw [Real.rpow_sub hl₀, Real.rpow_one]
      field_simp
      ring
    rw [hz] at hm
    have hbound : -(z^d)/2 ≤ w := by
      linarith only [hm, mul_le_mul_of_nonneg_right hle (show 0 ≤ z^d by positivity)]
    unfold envelope
    linarith only [mul_le_mul_of_nonneg_left hbound hP]

/-- The early odd-rank bound is part of the loss system in H5. -/
theorem early_boundary [NeZero N] {Cb ce C : ℝ} {β : ℝ≥0} (hN : 2701 ≤ N) (ho : Odd N)
    (h : F20b.EarlyLossSystem Cb (N+3) (1/2) ce 1 C L β) :
    let b := Cb * (N : ℝ) ^ (-(3 : ℤ)) + C * entryJ L ^ ce
    |pathH L N β| ≤ b ∧ (∀ i, |pathA L N i β| ≤ b) ∧ |pathK L N β| ≤ b ∧ |pathX L N β| ≤ b := by
  have hb : (β : ℝ).toNNReal = β := by simp
  have hsize (i : Fin N) := ((h N (by omega)).2.2.2.2.2.2 i).2.2
  have hbounds (i : Fin N) :
      0 ≤ pathH L N β ∧ 0 ≤ pathK L N β ∧ 0 ≤ pathX L N β ∧ 0 ≤ pathA L N i β ∧
      max (max (pathH L N β) (pathK L N β)) (max (pathX L N β) (pathA L N i β)) ≤
        Cb * (N : ℝ) ^ (-(3 : ℤ)) + C * entryJ L ^ ce := by
    have h' := hsize i
    change 0 ≤ pathH L N β ∧ 0 ≤ earlyK L N β ∧ 0 ≤ earlyX L N β ∧ 0 ≤ earlyA L N i β ∧
      _ ∧ (2701 ≤ N → Odd N →
        max (max (pathH L N β) (earlyK L N β)) (max (earlyX L N β) (earlyA L N i β)) ≤ _) at h'
    have hA : earlyA L N i β = pathA L N i β := by
      simp only [earlyA, pathA, normalizedMarkedPathDeficit, hb]
    have hK : earlyK L N β = pathK L N β := by
      simp only [earlyK, pathK, normalizedSecondMomentPathDeficit, hb]
    have hX : earlyX L N β = pathX L N β := by
      simp only [earlyX, pathX, spatialPathDeficitCoeff, hb]
    rw [hA, hK, hX] at h'
    exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2 hN ho⟩
  obtain ⟨hH, hK, hX, _, hm⟩ := hbounds 0
  simp only [max_le_iff] at hm
  refine ⟨by simpa only [abs_of_nonneg hH] using hm.1.1, ?_,
    by simpa only [abs_of_nonneg hK] using hm.1.2, by simpa only [abs_of_nonneg hX] using hm.2.1⟩
  intro i
  obtain ⟨_, _, _, ha, hm⟩ := hbounds i
  rw [abs_of_nonneg ha]
  exact le_trans (le_max_right _ _) ((max_le_iff.mp hm).2)

theorem rank_prod {n r : ℕ} (h : n ≤ r) :
    (∏ l ∈ Finset.Ico n r, ((l : ℝ)+2)/((l : ℝ)+1)) = ((r : ℝ)+1)/((n : ℝ)+1) := by
  induction r, h using Nat.le_induction with
  | base => simp [div_self (show (n:ℝ)+1 ≠ 0 by positivity)]
  | succ r h ih =>
    rw [Finset.prod_Ico_succ_top h, ih]
    push_cast
    field_simp
    ring

private theorem sum_kernel {n N : ℕ} (h : n ≤ N) (a : ℝ) (ha : 0 < (n : ℝ)+a) :
    (∑ r ∈ Finset.Ico n N, 1 / (((r : ℝ)+a)*((r : ℝ)+a+1))) =
      1/((n : ℝ)+a) - 1/((N : ℝ)+a) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ r h ih =>
    have hr : (n : ℝ) ≤ r := by exact_mod_cast h
    have hs : 0 < (r : ℝ)+a := by linarith
    rw [Finset.sum_Ico_succ_top h, ih]
    push_cast
    rw [show (r:ℝ)+1+a = (r:ℝ)+a+1 by ring]
    have hs' : 0 < (r:ℝ)+a+1 := by linarith
    field_simp
    ring

theorem rank_sum {n N : ℕ} (hn : 0 < n) (h : n ≤ N) :
    (∑ r ∈ Finset.Ico n N, ((1 : ℝ)/((r : ℝ)*((r : ℝ)+1)) +
      2/(((r : ℝ)+2)*((r : ℝ)+3)))) ≤ 3/(n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hn.trans_le h
  have h₀ := sum_kernel h 0 (by simpa using hn')
  have h₂ := sum_kernel h 2 (by positivity)
  simp only [add_zero] at h₀
  simp only [show ∀ x : ℝ, x + 2 + 1 = x + 3 from fun x => by ring] at h₂
  simp only [show ∀ x : ℝ, 2 / x = 2 * (1/x) from fun x => by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, h₀, h₂]
  have hm : 1/((n:ℝ)+2) ≤ 1/(n:ℝ) := by gcongr; linarith
  rw [show 3 / (n:ℝ) = 3*(1/(n:ℝ)) by ring]
  linarith only [hm, show 0 ≤ 1/(N:ℝ) by positivity, show 0 ≤ 1/((N:ℝ)+2) by positivity]

theorem retained_bound {n N : ℕ} (hn : 0 < n) (h : n ≤ N) {D : ℝ} (hD : 0 ≤ D) :
    retained N (D/(N:ℝ)^3) (Ksrc N (D/(N:ℝ)^3)) n +
      retained N (D/(N:ℝ)^3) (Xsrc N (D/(N:ℝ)^3)) n ≤ 22*D/((N:ℝ)*((n:ℝ)+1)) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn.trans_le h
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  let B := D/(N:ℝ)^3
  have grow : (N:ℝ)+1 ≤ 2*N := by linarith
  have grow' : (N:ℝ)+2 ≤ 3*N := by linarith
  have hb : ((N:ℝ)+1)*B ≤ 2*D/N := by
    calc
      _ ≤ 2*(N:ℝ)*B := by gcongr
      _ = (2*D/N) / N := by dsimp [B]; field_simp
      _ ≤ _ := (div_le_self (by positivity) hN)
  have hsum : (∑ r ∈ Finset.Ico n N, Ksrc N B r) + (∑ r ∈ Finset.Ico n N, Xsrc N B r) ≤ 18*D/N := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ r ∈ Finset.Ico n N, ((6*D/N)*(1/((r:ℝ)*((r:ℝ)+1))) +
          (12*D/N)*(1/(((r:ℝ)+2)*((r:ℝ)+3)))) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hn.trans_le (Finset.mem_Ico.mp hr).1
        have hH : QH N r * B ≤ (2*D/N)*(1/((r:ℝ)*((r:ℝ)+1))) := by
          rw [show QH N r * B = (((N:ℝ)*((N:ℝ)+1))*B)*(1/((r:ℝ)*((r:ℝ)+1))) by
            unfold QH; ring]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            _ ≤ ((N:ℝ)*(2*N))*B := by gcongr
            _ = _ := by dsimp [B]; field_simp
        have hA : QA N (r+1) * B ≤ (6*D/N)*(1/(((r:ℝ)+2)*((r:ℝ)+3))) := by
          rw [show QA N (r+1) * B = (((N:ℝ)+1)*((N:ℝ)+2)*B)*
              (1/(((r:ℝ)+2)*((r:ℝ)+3))) by unfold QA; push_cast; ring]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            _ ≤ ((2*(N:ℝ))*(3*N))*B := by gcongr
            _ = _ := by dsimp [B]; field_simp; ring
        calc
          _ = 3*(QH N r * B) + 2*(QA N (r+1) * B) := by unfold Ksrc Xsrc; ring
          _ ≤ _ := by
            convert add_le_add (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 3))
              (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 2)) using 1
            ring
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h₀ := sum_kernel h 0 (by simpa using hn₀)
        have h₂ := sum_kernel h 2 (by positivity)
        simp only [add_zero] at h₀
        simp only [show ∀ x : ℝ, x + 2 + 1 = x + 3 from fun x => by ring] at h₂
        have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
        have h₀' : 1/(n:ℝ) - 1/(N:ℝ) ≤ 1 := by
          linarith only [div_le_self (by norm_num : (0:ℝ) ≤ 1) hn₁, show 0 ≤ 1/(N:ℝ) by positivity]
        have h₂' : 1/((n:ℝ)+2) - 1/((N:ℝ)+2) ≤ 1 := by
          linarith only [div_le_self (by norm_num : (0:ℝ) ≤ 1)
            (show (1:ℝ) ≤ (n:ℝ)+2 by linarith), show 0 ≤ 1/((N:ℝ)+2) by positivity]
        rw [h₀, h₂]
        convert add_le_add (mul_le_mul_of_nonneg_left h₀' (show 0 ≤ 6*D/N by positivity))
          (mul_le_mul_of_nonneg_left h₂' (show 0 ≤ 12*D/N by positivity)) using 1
        ring
  change retained N B (Ksrc N B) n + retained N B (Xsrc N B) n ≤ _
  unfold retained
  calc
    _ = (2 * (((N:ℝ)+1)*B) + ((∑ r ∈ Finset.Ico n N, Ksrc N B r) +
      (∑ r ∈ Finset.Ico n N, Xsrc N B r))) / ((n:ℝ)+1) := by ring
    _ ≤ (2*(2*D/N)+18*D/N)/((n:ℝ)+1) := by gcongr
    _ = _ := by field_simp; ring

end
end Z6.Auxiliary657
