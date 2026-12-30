module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux3
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.EntryDyadicPositivePiecesAux5
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Assembly.SpatialMomentFlow
import Z6.Bridge.Critical

/-!
# Stopped spatial and volume moments
entry:coarse
-/

@[expose] public section

open Classical Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary1319
open Auxiliary527
open Finset (sum_range_succ sum_congr range)
noncomputable section

-- The coordinate weight X, the denominator B and the normalized weight W.
def X (i : Fin 6) (m : ℕ) (z : Pt) := (z i : ℝ) ^ (2*m)
def B (s : ℝ) (m : ℕ) : ℝ := (2*m).factorial * s^m
def W (i : Fin 6) (s : ℝ) (m : ℕ) (z : Pt) := X i m z / B s m
lemma xp (i : Fin 6) (n : ℕ) (z : Pt) : 0 ≤ X i n z := by
  rw [X, pow_mul]; positivity
lemma bp {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < B s n := by unfold B; positivity
lemma wp (i : Fin 6) {s : ℝ} (hs : 0 < s) (n : ℕ) (z : Pt) : 0 ≤ W i s n z :=
  div_nonneg (xp ..) (bp hs n).le

private lemma evens (m : ℕ) (f : ℕ → ℝ) (h : ∀ k, f (2*k+1) = 0) :
    ∑ j ∈ range (2*m+1), f j = ∑ j ∈ range (m+1), f (2*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, show 2*m+2=2*m+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, h, sum_range_succ _ (m+1), Nat.mul_succ]
    ring

-- Average over the two signs of the first coordinate to cancel odd terms.
private lemma expand (i : Fin 6) {s : ℝ} (hs : 0 < s) (m : ℕ) (x y : Pt) :
    W i s m (x+y) + W i s m (-x+y) =
      2 * ∑ k ∈ range (m+1), W i s k x * W i s (m-k) y := by
  simp only [W, X, Pi.add_apply, Int.cast_add, Pi.neg_apply, Int.cast_neg, ← add_div,
    add_pow, ← Finset.sum_add_distrib]
  rw [evens m _ (fun k => by rw [Odd.neg_pow (show Odd (2*k+1) from ⟨k,rfl⟩)]; ring),
    Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h : k ≤ m := by simpa using hk
  have a := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left 2 h)
  rw [← Nat.mul_sub] at a
  have b : ((2*m).choose (2*k) : ℝ) * (2*k).factorial * (2*(m-k)).factorial =
      (2*m).factorial := by exact_mod_cast a
  rw [Even.neg_pow (even_two_mul k), ← Nat.mul_sub]
  unfold B
  have hpow : s^m = s^k * s^(m-k) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [hpow]
  field_simp
  linear_combination 2 * (x i : ℝ) ^ (2*k) * (y i : ℝ) ^ (2*(m-k)) * b

def E (w : Pt → ℝ) (f : Pt → ℝ≥0∞) := ∑' z, ENNReal.ofReal (w z) * f z

-- Nonnegative sums allow reindexing before we know that the moment is finite.
lemma econv (i : Fin 6) {s : ℝ} (hs : 0 < s) (m : ℕ) {f : Pt → ℝ≥0∞}
    (hf : ∀ z, f (-z) = f z) (g : Pt → ℝ≥0∞) :
    E (W i s m) (f ⋆ᵣ₊ g) =
      ∑ k ∈ range (m+1), E (W i s k) f * E (W i s (m-k)) g := by
  let a (x y : Pt) := ENNReal.ofReal (W i s m (x+y)) * (f x * g y)
  apply (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)).mp
  rw [E, Auxiliary519.conv_sum]
  change 2 * (∑' x, ∑' y, a x y) = _
  rw [two_mul]
  conv_lhs => rhs; rw [← (Equiv.neg Pt).tsum_eq]
  rw [← tsum_add]
  simp only [Equiv.neg_apply, ← tsum_add, a, hf, ← add_mul,
    ← ENNReal.ofReal_add (wp i hs _ _) (wp i hs _ _), expand i hs,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (wp i hs _ _) (wp i hs _ _)),
    ENNReal.ofReal_mul (wp i hs _ _), mul_assoc, ENNReal.tsum_mul_left, Finset.sum_mul]
  simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp only [E, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  exact tsum_congr fun x => tsum_congr fun y => by ac_rfl

variable {L : ℕ} {b : ℝ≥0}
def S (L : ℕ) (t : ℝ) := entryQJ L * chiReal L t
def U (L : ℕ) (i : Fin 6) (n : ℕ) (t : ℝ) :=
  (∑' z, X i n z * normalizedTwoPoint L t.toNNReal z) / B (S L t) n
def Jc (L : ℕ) (i : Fin 6) (n : ℕ) (t : ℝ) :=
  (∑' z, X i n z * interaction L z) / B (S L t) n
lemma crit (h : (b : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa
lemma sp (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < S L b :=
  mul_pos (Auxiliary519.qpos hl) (chiReal_pos (crit hb))
lemma up (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) (n : ℕ) :
    0 ≤ U L i n b := div_nonneg (tsum_nonneg fun _ =>
  mul_nonneg (xp ..) (normalizedTwoPoint_nonneg ..)) (bp (sp hl hb) n).le
lemma uz (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) : U L i 0 b = 1 := by
  simp [U, X, B, tsum_normalizedTwoPoint hb]
lemma uinit (L : ℕ) (i : Fin 6) {n : ℕ} (hn : 1 ≤ n) : U L i n 0 = 0 := by
  unfold U
  rw [tsum_eq_single 0]
  · simp [X, Nat.ne_of_gt hn]
  intro z hz
  simp [normalizedTwoPoint, Auxiliary523.twoPoint_zero, Auxiliary523.atm, hz]
lemma sx (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) (n : ℕ) :
    Summable (fun z => X i n z * normalizedTwoPoint L b z) := by
  by_cases h : b = 0
  · subst b
    apply summable_of_ne_finset_zero (s := {0})
    intro z hz
    simp [normalizedTwoPoint, Auxiliary523.twoPoint_zero, Auxiliary523.atm, show z ≠ 0 by simpa using hz]
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (xp ..) (normalizedTwoPoint_nonneg ..))
    (fun z => mul_le_mul_of_nonneg_right ?_ (normalizedTwoPoint_nonneg ..))
    (spatial_moment_flow hl (pos_of_ne_zero h) hb (2*n)).1
  rw [X, ← Even.pow_abs (even_two_mul n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [latticeEuclid] using PiLp.norm_apply_le (latticeEuclid z) i) _
lemma jm (hl : 1 ≤ L) : ∑' z, interaction L z = 1 := by
  rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hl]
lemma sj (L : ℕ) (i : Fin 6) (n : ℕ) :
    Summable (fun z => X i n z * interaction L z) :=
  summable_of_ne_finset_zero (s := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)))
    fun z hz => by rw [Bridge.interaction_eq_zero_of_notMem L z hz, mul_zero]
lemma jp (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) (n : ℕ) :
    0 ≤ Jc L i n b := div_nonneg (tsum_nonneg fun _ =>
  mul_nonneg (xp ..) (Bridge.interaction_nonneg ..)) (bp (sp hl hb) n).le
lemma jb (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) (n : ℕ) :
    Jc L i n b ≤ 1 := by
  have hs := sp hl hb
  have hq : (L : ℝ)^2 ≤ entryQJ L := by
    have hj := entryJ_pos hl
    have hh : (rangeCount L : ℝ) * entryJ L = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast (rangeCount_pos hl).ne')
    rw [rangeCount_cast, sub_mul, one_mul] at hh
    rw [entryQJ_eq, mul_assoc, mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (2*(L:ℝ)+1)^6 * entryJ L by linarith)
      (show 0 ≤ 2*(L:ℝ)*(L+1) by positivity)]
  rw [Jc, div_le_one (bp hs _)]
  refine ((sj L i n).tsum_le_tsum (g := fun z => B (S L b) n * interaction L z)
    (fun z => ?_) ((Bridge.summable_interaction L).mul_left _)).trans_eq (by
      rw [tsum_mul_left, jm hl, mul_one])
  rw [interaction_eq_ite]
  split_ifs with h
  · refine mul_le_mul_of_nonneg_right ?_ (entryJ_pos hl).le
    rw [X, pow_mul]
    have ha : |(z i : ℝ)| ≤ L := by exact_mod_cast h.2 i
    exact (pow_le_pow_left₀ (sq_nonneg _) (((sq_le_sq' (abs_le.mp ha).1
      (abs_le.mp ha).2).trans hq).trans (le_mul_of_one_le_right (Auxiliary519.qpos hl).le
        (one_le_chiReal (crit hb)))) n).trans (le_mul_of_one_le_left (pow_nonneg hs.le n)
          (by exact_mod_cast Nat.factorial_pos (2*n)))
  · simp

lemma ewt {f : Pt → ℝ≥0∞} (hf : ∀ z, f z ≠ ⊤) {i : Fin 6} {s : ℝ} (hs : 0 < s)
    {n : ℕ} (h : Summable fun z => X i n z * (f z).toReal) :
    E (W i s n) f = ENNReal.ofReal ((∑' z, X i n z * (f z).toReal) / B s n) := by
  rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg
    (fun z => div_nonneg (mul_nonneg (xp ..) ENNReal.toReal_nonneg) (bp hs _).le)
    (h.div_const _)]
  exact tsum_congr fun z => by rw [mul_div_right_comm, ← W, ENNReal.ofReal_mul (wp i hs n z),
    ENNReal.ofReal_toReal (hf z)]

lemma st (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) (n : ℕ) :
    Summable (fun z => X i n z * (twoPoint L b z).toReal) := by
  refine ((sx hl hb i n).mul_right (chiReal L b)).congr fun z => ?_
  rw [normalizedTwoPoint, mul_assoc, div_mul_cancel₀ _ (chiReal_pos (crit hb)).ne']

lemma et (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) (n : ℕ) :
    E (W i (S L b) n) (twoPoint L b) = ENNReal.ofReal (chiReal L b * U L i n b) := by
  rw [ewt (twoPoint_ne_top L b) (sp hl hb) (st hl hb i n)]
  simp only [U, Real.toNNReal_coe, normalizedTwoPoint, ← mul_div_assoc, tsum_div_const]
  have := chiReal_pos (crit hb)
  congr 1; field_simp

lemma ej (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6) (n : ℕ) :
    E (W i (S L b) n) (jE L) = ENNReal.ofReal (Jc L i n b) := by
  rw [ewt (f := jE L) (fun _ => ENNReal.ofReal_ne_top) (sp hl hb)]
  · simp only [Jc, jE, ENNReal.toReal_ofReal (Bridge.interaction_nonneg ..)]
  · simpa only [jE, ENNReal.toReal_ofReal (Bridge.interaction_nonneg ..)] using sj L i n

def R (m : ℕ) (j u : ℕ → ℝ) :=
  ∑ h ∈ range m, ∑ l ∈ range m, if h + l ≤ m then j (m-h-l) * u h * u l else 0

-- Separate the two copies of the top moment from the lower orders.
lemma splitR {m : ℕ} (hm : 1 ≤ m) {j u : ℕ → ℝ} (hj : j 0 = 1) (hu : u 0 = 1) :
    (∑ h ∈ range (m+1), ∑ l ∈ range (m-h+1), u h * (u l * j (m-h-l))) =
      2 * u m + R m j u := by
  have row (h : ℕ) (hh : h ∈ range m) :
      (∑ l ∈ range (m-h+1), u h * (u l * j (m-h-l))) =
        (∑ l ∈ range m, if h+l ≤ m then j (m-h-l) * u h * u l else 0) +
          if h = 0 then u m else 0 := by
    have ha := Finset.mem_range.mp hh
    calc
      _ = ∑ l ∈ range (m+1), if h+l ≤ m then j (m-h-l) * u h * u l else 0 := by
        rw [← Finset.sum_filter]
        have he : (range (m+1)).filter (fun l => h+l ≤ m) = range (m-h+1) := by
          ext; simp; omega
        rw [he]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_range_succ]; by_cases hz : h = 0
        · simp [hz, hj, hu]
        · simp [hz, show ¬h+m ≤ m by omega]
  rw [sum_range_succ, sum_congr rfl row, Finset.sum_add_distrib]
  simp [R, hj, hu, show 0 < m from hm]; ring

-- Associate the two copies of the two-point function on the left, so their
-- orders are the two outer indices used in the statement.
lemma ek (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6)
    {m : ℕ} (hm : 1 ≤ m) :
    E (W i (S L b) m) (contractedPairKernel L b (jE L)) = ENNReal.ofReal (chiReal L b ^ 2 *
      (2 * U L i m b + R m (fun n => Jc L i n b) (fun n => U L i n b))) := by
  have h0 : Jc L i 0 b = 1 := by simp [Jc,X,B,jm hl]
  rw [contractedPairKernel, conv_comm, conv_assoc, econv i (sp hl hb) _ (twoPoint_neg L b),
    ← splitR hm (j := fun n => Jc L i n b) (u := fun n => U L i n b) h0 (uz hb i)]
  have hc := chiReal_pos (crit hb)
  simp only [econv i (sp hl hb) _ (twoPoint_neg L b), et hl hb, ej hl hb,
    Finset.mul_sum]
  have hp (h l : ℕ) : 0 ≤ chiReal L b ^ 2 *
      (U L i h b * (U L i l b * Jc L i (m-h-l) b)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (up hl hb ..) (mul_nonneg (up hl hb ..) (jp hl hb ..)))
  rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => Finset.sum_nonneg fun l _ => hp h l)]
  refine sum_congr rfl fun h _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => hp h l)]
  refine sum_congr rfl fun l _ => ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hc.le (up hl hb i l)),
    ← ENNReal.ofReal_mul (mul_nonneg hc.le (up hl hb i h))]
  congr 1; ring

lemma kfin (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Pt) : contractedPairKernel L b (jE L) z ≠ ⊤ := by
  have ht : ∑' z, twoPoint L b z ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hb).ne
  exact conv_ne_top (tsum_jE_ne_top L) (tsum_conv_ne_top ht ht) z

lemma ksum (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin 6)
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun z => X i m z * (contractedPairKernel L b (jE L) z).toReal) ∧
    (∑' z, X i m z * (contractedPairKernel L b (jE L) z).toReal) / B (S L b) m = chiReal L b ^ 2 *
      (2 * U L i m b + R m (fun n => Jc L i n b) (fun n => U L i n b)) := by
  have e := ek hl hb i hm
  have f := ENNReal.summable_toReal (show E (W i (S L b) m) (contractedPairKernel L b (jE L)) ≠ ⊤ by
    rw [e]; exact ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (wp i (sp hl hb) m _)] at f
  have a : Summable (fun z => X i m z * (contractedPairKernel L b (jE L) z).toReal) := by
    refine (f.mul_right (B (S L b) m)).congr fun z => ?_
    rw [W, mul_right_comm, div_mul_cancel₀ _ (bp (sp hl hb) m).ne']
  rw [ewt (kfin hb) (sp hl hb) a] at e
  refine ⟨a, (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (tsum_nonneg fun z =>
    mul_nonneg (xp ..) ENNReal.toReal_nonneg) (bp (sp hl hb) m).le) ?_).mp e⟩
  refine mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (up hl hb ..))
    (Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun l _ => ?_))
  split_ifs
  · exact mul_nonneg (mul_nonneg (jp hl hb ..) (up hl hb ..)) (up hl hb ..)
  · exact le_rfl

structure Piv (L : ℕ) : Prop where
  pos : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b
  dc : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
    DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b
  pt : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → ∀ z,
    DifferentiableWithinAt ℝ (fun t : ℝ => (twoPoint L t.toNNReal z).toReal) (Ici 0) b ∧
    dtau L b z ≤ (contractedPairKernel L b (jE L) z).toReal

-- Dominate the derivative series by the contracted kernel at a strictly
-- larger subcritical intensity. This also works at zero.
lemma weighted (p : Piv L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {w : Pt → ℝ} (hw : ∀ z, 0 ≤ w z)
    (ht : ∀ c : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L →
      Summable (fun z => w z * (twoPoint L c z).toReal))
    (hk : ∀ c : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L →
      Summable (fun z => w z * (contractedPairKernel L c (jE L) z).toReal)) :
    HasDerivWithinAt (fun t : ℝ => ∑' z, w z * (twoPoint L t.toNNReal z).toReal)
      (∑' z, w z * dtau L b z) (Ici 0) b ∧
    (∑' z, w z * dtau L b z) ≤ ∑' z, w z * (contractedPairKernel L b (jE L) z).toReal := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have ha (x : ℝ) (hx : x ∈ Icc (0:ℝ) c) :=
    (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hx.2)).trans_lt hc
  have hd := Auxiliary519.deriv_series (d := fun z x => w z * dtau L x z)
    (f := fun z t => w z * (twoPoint L t.toNNReal z).toReal)
    b.coe_nonneg (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hbc)) (hk c hc)
    (fun x hx => ht _ (ha x hx)) (by
      intro z x hx
      have h := (p.pt _ (ha x hx) z).1
      rw [Real.coe_toNNReal _ hx.1] at h
      exact h.hasDerivWithinAt.const_mul _) (by
      intro z x hx
      have h := (p.pt _ (ha x hx) z).2
      rw [Real.coe_toNNReal _ hx.1] at h
      rw [Real.norm_of_nonneg (mul_nonneg (hw _) (dtau_nonneg ..))]
      have e := Real.toNNReal_le_iff_le_coe.mpr hx.2
      have a := Auxiliary519.twoPoint_mono_intensity L e
      exact mul_le_mul_of_nonneg_left (h.trans (ENNReal.toReal_mono (kfin hc z)
        (conv_mono (fun _ => le_rfl) (conv_mono a a) z))) (hw _))
  exact ⟨hd.1, hd.2.tsum_le_tsum (fun z =>
    mul_le_mul_of_nonneg_left (p.pt b hb z).2 (hw z)) (hk b hb)⟩

def scaled (L : ℕ) (w : Pt → ℝ) (F : ℝ) (m : ℕ) (t : ℝ) :=
  (∑' z, w z * normalizedTwoPoint L t.toNNReal z) / (F * S L t ^ m)

-- The extra power of susceptibility comes from the normalization of μ.
lemma calculus (p : Piv L) (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {w : Pt → ℝ} {F : ℝ} (hf : 0 < F) (m : ℕ) {d : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ => ∑' z, w z * (twoPoint L t.toNNReal z).toReal)
      d (Ici 0) b) :
    DifferentiableWithinAt ℝ (scaled L w F m) (Ici 0) b ∧
    timeDeriv L (scaled L w F m) b + (m + 1 : ℝ) * scaled L w F m b =
      (flowG L b)⁻¹ * (d / (F * S L b ^ m) / chiReal L b ^ 2) := by
  have hc := chiReal_pos (crit hb)
  have hq := Auxiliary519.qpos hl
  have hg := p.pos _ hb
  have dc : HasDerivWithinAt (chiReal L) (flowG L b * chiReal L b ^ 2) (Ici 0) b := by
    rw [flowG, div_mul_cancel₀ _ (by positivity)]
    exact (p.dc _ hb).hasDerivWithinAt
  have e (t : ℝ) (ht : 0 ≤ t) : scaled L w F m t =
      (∑' z, w z * (twoPoint L t.toNNReal z).toReal) /
        (F * entryQJ L ^ m * chiReal L t ^ (m+1)) := by
    simp only [scaled, normalizedTwoPoint, Real.coe_toNNReal _ ht, ← mul_div_assoc,
      tsum_div_const, S, mul_pow, pow_succ, div_div]
    ring
  have h := (hd.div (((dc.pow (m+1)).const_mul (F * entryQJ L ^ m))) (by simp only [Pi.pow_apply]; positivity)
    ).congr_of_eventuallyEq (f₁ := scaled L w F m) (by
      filter_upwards [self_mem_nhdsWithin] with t ht using e t ht) (e _ b.coe_nonneg)
  refine ⟨h.differentiableWithinAt, ?_⟩
  rw [timeDeriv_eq _ b.coe_nonneg (crit hb), h.derivWithin
    (uniqueDiffOn_Ici 0 _ b.coe_nonneg), e _ b.coe_nonneg, S, mul_pow, pow_succ]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.mul_apply, Pi.pow_apply, pow_succ]
  field_simp
  ring

lemma ud (p : Piv L) (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i : Fin 6) {m : ℕ} (hm : 1 ≤ m) :
    DifferentiableWithinAt ℝ (U L i m) (Ici 0) b ∧
    timeDeriv L (U L i m) b + ((m : ℝ) + 1 - 2 / flowG L b) * U L i m b ≤
      (flowG L b)⁻¹ * R m (fun n => Jc L i n b) (fun n => U L i n b) := by
  obtain ⟨hd, he⟩ := weighted p hb (xp i m) (fun _ h => st hl h i m)
    (fun _ h => (ksum hl h i hm).1)
  have a := calculus p hl hb (F := (2*m).factorial) (by positivity) m hd
  refine ⟨a.1, ?_⟩
  have h := div_le_div_of_nonneg_right he (bp (sp hl hb) m).le
  rw [(ksum hl hb i hm).2] at h
  have hh := (div_le_iff₀' (pow_pos (chiReal_pos (crit hb)) 2)).mpr h
  have f := a.2.trans_le (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (p.pos _ hb).le))
  change timeDeriv L (U L i m) b + _ * U L i m b ≤ _ at f
  rw [div_eq_mul_inv]
  linarith only [f]

-- Sum one geometric progression before estimating the outer sum by m times
-- its largest allowed summand. This leaves only a linear factor in m.
lemma prefix_le {D A : ℝ} (hd : 1 ≤ D) (ha : 2 ≤ A) (u : ℕ → ℝ)
    (hz : u 0 = 1) (n : ℕ) (hn : 1 ≤ n)
    (hu : ∀ j, 1 ≤ j → j ≤ n → u j ≤ D*A^(j-1)) :
    ∑ j ∈ range (n+1), u j ≤ 2*D*A^(n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    have h := hu (n+1) (by omega) le_rfl
    by_cases e : n = 0
    · subst n; simp [hz] at h ⊢; linarith
    have h' := ih (by omega) (fun j hj hj' => hu j hj (by omega))
    rw [Nat.add_sub_cancel] at h ⊢
    have : 2*D*A^(n-1) ≤ D*A^n := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega),pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ha
        (show 0 ≤ D*A^(n-1) by exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _))]
    linarith

lemma rle {D A : ℝ} (hd : 1 ≤ D) (ha : 2 ≤ A) {j u : ℕ → ℝ} (hz : u 0 = 1)
    (hj : ∀ n, j n ≤ 1) (hp : ∀ n, 0 ≤ u n) {m : ℕ} (hm : 2 ≤ m)
    (hu : ∀ n, 1 ≤ n → n < m → u n ≤ D*A^(n-1)) :
    R m j u ≤ m * (2*D^2*A^(m-2)) := by
  have hd' : 0 < D := by linarith
  have ha' : 0 < A := by linarith
  unfold R
  rw [← Finset.card_range m, ← nsmul_eq_mul, ← Finset.sum_const, Finset.card_range]
  refine Finset.sum_le_sum fun h hh => ?_
  have hh' := Finset.mem_range.mp hh
  let n := min (m-1) (m-h)
  have hn : 1 ≤ n := by unfold n; omega
  have hn' : n < m := by unfold n; omega
  have he : (range m).filter (fun l => h+l ≤ m) = range (n+1) := by
    ext; simp [n]; omega
  rw [← Finset.sum_filter, he]
  calc
    _ ≤ ∑ l ∈ range (n+1), u h * u l := Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hp h) (hj _)) (hp l)
    _ ≤ u h * (2*D*A^(n-1)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (prefix_le hd ha u hz n hn
        (fun k hk hk' => hu k hk (by omega))) (hp h)
    _ ≤ D*A^(h-1) * (2*D*A^(n-1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      by_cases hh0 : h = 0
      · simpa [hh0,hz] using hd
      exact hu h (by omega) hh'
    _ = _ := by
      have : h-1+(n-1) = m-2 := by unfold n; omega
      rw [← this, pow_add]; ring

-- At a maximum away from zero the left derivative is nonnegative, including
-- when the maximum occurs at the right endpoint.
lemma max_point {f : ℝ → ℝ} {b : ℝ≥0} (hf : ∀ t ∈ Icc (0:ℝ) b,
    DifferentiableWithinAt ℝ f (Ici 0) t) (hb : f 0 < f b) :
    ∃ t : ℝ≥0, t ≤ b ∧ f b ≤ f t ∧ 0 ≤ derivWithin f (Ici 0) t := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr b.coe_nonneg)
    (show ContinuousOn f (Icc (0:ℝ) b) from fun t ht =>
      (hf t ht).continuousWithinAt.mono Icc_subset_Ici_self)
  have e := h (right_mem_Icc.mpr b.coe_nonneg)
  have hx0 : 0 < x := hx.1.lt_of_ne fun a => by subst x; exact (hb.trans_le e).false
  refine ⟨x.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hx.2, ?_⟩
  rw [Real.coe_toNNReal _ hx.1]
  refine ⟨e, ?_⟩
  have ht := ((hf x hx).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx0)).hasDerivWithinAt
    (s := Iio x)
  have ht' := hasDerivWithinAt_iff_tendsto_slope.mp ht
  rw [sdiff_singleton_eq_self (show x ∉ Iio x from lt_irrefl _)] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx0)] with y hy hy0
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h (show y ∈ Icc (0:ℝ) b from
    ⟨le_of_lt hy0, (le_of_lt hy).trans hx.2⟩))) (sub_nonpos.mpr (le_of_lt hy))

-- Use D times A to the power n minus one as the induction bound. The spare
-- power of A absorbs the lower-order convolution terms at a maximum.
lemma ubound (p : Piv L) (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {D A : ℝ} (hd : 1 ≤ D) (ha : A = 16*D) (i : Fin 6)
    (past : ∀ t : ℝ≥0, t ≤ b → 9/10 ≤ flowG L t ∧ U L i 1 t ≤ D) (m : ℕ) :
    U L i m b ≤ A^m := by
  have ha' : 2 ≤ A := by linarith
  have hdp : 0 < D := by linarith
  have hap : 0 < A := by linarith
  have hs (t : ℝ≥0) (ht : t ≤ b) := (ENNReal.coe_le_coe.mpr ht).trans_lt hb
  suffices ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ≥0, a ≤ b → U L i n a ≤ D*A^(n-1) by
    by_cases h : m = 0
    · simp [h, uz hb]
    refine (this m (by omega) b le_rfl).trans ?_
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn a hab
    by_cases he : n = 1
    · simpa [he] using (past a hab).2
    have hn' : 2 ≤ n := by omega
    by_contra! h
    have hdif (t : ℝ) (ht : t ∈ Icc (0:ℝ) a) :
        DifferentiableWithinAt ℝ (U L i n) (Ici 0) t := by
      have d := (ud p hl (hs _ ((Real.toNNReal_le_iff_le_coe.mpr ht.2).trans hab)) i hn).1
      rwa [Real.coe_toNNReal _ ht.1] at d
    obtain ⟨t,ht,hu,hder⟩ := max_point hdif (by rw [uinit L i hn]; exact lt_trans (by positivity) h)
    have ht' := ht.trans hab
    have htc := hs t ht'
    have hg := (past t ht').1
    have hg' := p.pos _ htc
    have hi : (flowG L t)⁻¹ ≤ 5/4 := by rw [inv_le_iff_one_le_mul₀ hg']; linarith
    have hm : (2:ℝ) ≤ n := by exact_mod_cast hn'
    have hr := rle hd ha' (uz htc i) (jb hl htc i) (up hl htc i) hn'
      (fun k hk hkn => ih k hkn hk t ht')
    have hv := (ud p hl htc i hn).2.trans
      (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hg'.le))
    have hx := hv.trans (mul_le_mul_of_nonneg_right
      (show (flowG L t)⁻¹ ≤ 2 by linarith) (by positivity))
    have hy : 0 ≤ timeDeriv L (U L i n) t := by
      rw [timeDeriv_eq _ t.coe_nonneg (crit htc)]
      exact div_nonneg hder (mul_pos hg' (chiReal_pos (crit htc))).le
    have hz : (n : ℝ)/4 ≤ n + 1 - 2 / flowG L t := by rw [div_eq_mul_inv (2:ℝ)]; linarith
    have hm' := (mul_lt_mul_of_pos_left (h.trans_le hu) (show 0 < (n:ℝ)/4 by linarith)).trans_le
      (mul_le_mul_of_nonneg_right hz (up hl htc i n))
    rw [show n-1 = n-2+1 by omega, pow_succ, ha] at hm'
    rw [ha] at hx
    linarith only [hm', hx, hy]

lemma comp (i : Fin 6) (z : Pt) : X i 1 z ≤ ‖latticeEuclid z‖ ^ 2 := by
  rw [Auxiliary519.wsq]
  exact Finset.single_le_sum (f := fun i => (z i : ℝ)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

def rad (m : ℕ) (z : Pt) := ‖latticeEuclid z‖ ^ (2*m)
lemma rp (m : ℕ) (z : Pt) : 0 ≤ rad m z := pow_nonneg (norm_nonneg _) _
-- Pass from coordinate estimates to radial estimates by taking a largest coordinate.
lemma radial (m : ℕ) {f : Pt → ℝ} (hf : ∀ z, 0 ≤ f z)
    (ht : ∀ i, Summable fun z => X i m z * f z) :
    Summable (fun z => rad m z * f z) ∧
    ∀ C : ℝ, (∀ i, (∑' z, X i m z * f z) ≤ C) →
      (∑' z, rad m z * f z) ≤ 6^m * (6*C) := by
  have h (z : Pt) : rad m z * f z ≤ (6:ℝ)^m * ∑ i, X i m z * f z := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (z i : ℝ)^2)
      Finset.univ_nonempty
    have a : ‖latticeEuclid z‖ ^ 2 ≤ 6*(z i : ℝ)^2 := by
      rw [Auxiliary519.wsq]
      exact (Finset.sum_le_sum hi).trans_eq (by simp)
    rw [rad, pow_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) a m) (hf z)).trans ?_
    rw [mul_pow, mul_assoc, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => X j m z * f z) (fun _ _ => mul_nonneg (xp ..) (hf z))
        (Finset.mem_univ i)) (by positivity)
  have hs := (summable_sum (s := Finset.univ) (fun i _ => ht i)).mul_left ((6:ℝ)^m)
  have hr := Summable.of_nonneg_of_le (fun z => mul_nonneg (rp m z) (hf z)) h hs
  refine ⟨hr, fun C hc => (hr.tsum_le_tsum h hs).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ht i)]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun i _ => hc i)).trans_eq
    (by simp)) (by positivity)

lemma mu_bound (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) {A : ℝ}
    (hu : ∀ i n, U L i n b ≤ A^n) (m : ℕ) :
    twoPointMoment L b (2*m) ≤ 6 * (6*A)^m * B (S L b) m := by
  refine ((radial m (normalizedTwoPoint_nonneg L b) (fun i => sx hl hb i m)).2
    (A^m * B (S L b) m) (fun i => ?_)).trans_eq (by rw [mul_pow]; ring)
  have h := (div_le_iff₀ (bp (sp hl hb) m)).mp (hu i m)
  simpa only [Real.toNNReal_coe] using h

-- The fourth moment of the pivotal upper bound follows from the same
-- coordinate recursion at order two.
lemma kfour (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {A : ℝ} (ha : 2 ≤ A) (hu : ∀ i n, U L i n b ≤ A^n) :
    (∑' z, rad 2 z * (contractedPairKernel L b (jE L) z).toReal) / (1 * S L b ^ 2) / chiReal L b ^ 2 ≤
      100000 * A^2 := by
  have hc := chiReal_pos (crit hb)
  have hs := sp hl hb
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have h (i : Fin 6) :=
    rle (show 1 ≤ A by linarith) ha (uz hb i) (jb hl hb i) (up hl hb i)
      (show 2 ≤ 2 from le_rfl) (fun n hn hn' => by
        have : n = 1 := by omega
        simpa [this] using hu i 1)
  refine ((radial 2 (f := fun z => (contractedPairKernel L b (jE L) z).toReal) (fun _ => ENNReal.toReal_nonneg)
    (fun i => (ksum hl hb i (by decide : 1 ≤ 2)).1)).2
      (chiReal L b ^ 2 * (6*A^2) * B (S L b) 2) (fun i => ?_)).trans ?_
  · rw [← div_le_iff₀ (bp hs 2), (ksum hl hb i (by decide : 1 ≤ 2)).2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have r := h i
    norm_num at r
    linarith [hu i 2]
  · norm_num [B, Nat.factorial]
    linarith [show 0 ≤ A^2 * chiReal L b ^ 2 * S L b ^ 2 by positivity]

lemma nfour (p : Piv L) (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {A : ℝ} (ha : 2 ≤ A) (hu : ∀ i n, U L i n b ≤ A^n) (hg : 9/10 ≤ flowG L b) :
    let N (t : ℝ) := twoPointMoment L t.toNNReal 4 / S L t ^ 2
    twoPointMoment L b 4 ≤ 200000 * A^2 * S L b ^ 2 ∧
    DifferentiableWithinAt ℝ N (Ici 0) b ∧
    timeDeriv L N b + (3 - 2 / flowG L b) * N b ≤ 200000 * A^2 := by
  intro N
  have he : N = scaled L (rad 2) 1 2 := by funext t; simp only [N,scaled,one_mul]; rfl
  have hs := sp hl hb
  have hc := chiReal_pos (crit hb)
  have hg' := p.pos _ hb
  have h0 : 0 ≤ N b := by
    simp only [N, twoPointMoment, Real.toNNReal_coe]
    exact div_nonneg (tsum_nonneg fun z => mul_nonneg (by positivity)
      (normalizedTwoPoint_nonneg ..)) (sq_nonneg _)
  obtain ⟨hd, he'⟩ := weighted p hb (rp 2)
    (fun _ h => (radial 2 (fun _ => ENNReal.toReal_nonneg) (st hl h · 2)).1)
    (fun _ h => (radial 2 (fun _ => ENNReal.toReal_nonneg)
      (fun i => (ksum hl h i (by decide : 1 ≤ 2)).1)).1)
  have d := calculus p hl hb (F := 1) one_pos 2 hd
  rw [← he] at d
  refine ⟨?_,d.1,?_⟩
  · have a := mu_bound hl hb hu 2
    norm_num [B,Nat.factorial] at a
    linarith [show 0 ≤ A^2 * S L b ^ 2 by positivity]
  · have a := (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he'
      (show 0 ≤ 1 * S L b ^ 2 by positivity)) (sq_nonneg _)).trans (kfour hl hb ha hu)
    have f := d.2.trans_le (mul_le_mul_of_nonneg_left a (inv_nonneg.mpr hg'.le))
    have g := f.trans (mul_le_mul_of_nonneg_right (show (flowG L b)⁻¹ ≤ 2 by
      rw [inv_le_iff_one_le_mul₀ hg']; linarith) (by positivity))
    norm_num at g
    linarith [mul_nonneg (show 0 ≤ 2 / flowG L b by positivity) h0]

lemma geom {a : ℝ} (ha : 0 ≤ a) :
    (∑' n : ℕ, ENNReal.ofReal (a * (1/2:ℝ)^n)) = ENNReal.ofReal (a*2) := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (h.summable.mul_left a),
    tsum_mul_left, h.tsum_eq]
  norm_num

-- The even exponential series dominates half the exponential on the real line.
lemma spatial_exp (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {A c : ℝ} (_hc : 0 < c) (ha : 2 ≤ A) (hca : c^2*(6*A) ≤ 1/2)
    (hu : ∀ i n, U L i n b ≤ A^n) :
    (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt (S L b)) *
      normalizedTwoPoint L b z)) ≤ ENNReal.ofReal 24 := by
  have hs := sp hl hb
  let a (n : ℕ) := 2 * (c^2)^n / B (S L b) n
  have hp (n : ℕ) : 0 ≤ a n := div_nonneg (by positivity) (bp hs n).le
  let μ := normalizedTwoPoint L b
  have hm (z : Pt) : 0 ≤ μ z := normalizedTwoPoint_nonneg ..
  calc
    _ ≤ ∑' z, ∑' n, ENNReal.ofReal (a n) * ENNReal.ofReal (rad n z * μ z) := by
      refine tsum_le_tsum fun z => ?_
      let x := c * ‖latticeEuclid z‖ / Real.sqrt (S L b)
      have h : Real.exp x ≤ 2 * Real.cosh x := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (hm z))).trans_eq ?_
      have hsum := ((Real.hasSum_cosh x).mul_left 2).mul_right (μ z)
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
        (mul_nonneg (by norm_num) (div_nonneg ((even_two_mul n).pow_nonneg _) (by positivity)))
        (hm z)) hsum.summable]
      refine tsum_congr fun n => ?_
      rw [← ENNReal.ofReal_mul (hp n)]
      congr 1
      simp only [a,B,x,rad,div_pow,mul_pow,pow_mul,Real.sq_sqrt hs.le]
      ring
    _ = ∑' n, ENNReal.ofReal (a n) * ENNReal.ofReal (twoPointMoment L b (2*n)) := by
      rw [tsum_comm]
      refine tsum_congr fun n => ?_
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
        (fun z => mul_nonneg (rp n z) (hm z))
        (radial n hm (fun i => sx hl hb i n)).1]
      rfl
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (12 * (1/2:ℝ)^n) := by
      refine tsum_le_tsum fun n => ?_
      rw [← ENNReal.ofReal_mul (hp n)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (mu_bound hl hb hu n) (hp n)).trans ?_
      have hp' : 0 ≤ c^2*(6*A) := by
        have : 0 ≤ A := by linarith
        positivity
      apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' hca n) (by norm_num))
      rw [mul_pow]
      apply le_of_eq
      unfold a
      have := bp hs n
      field_simp
      ring
    _ = _ := by rw [geom (by norm_num)]; norm_num

-- Before entry, bound the second moment by the initial fourth moment and mass.
lemma initial_second (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {C : ℝ} (hc : 1 ≤ C)
    (hs : Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z))
    (hm : twoPointMoment L b 4 ≤ C * S L b ^ 2) (i : Fin 6) :
    U L i 1 b ≤ C + 1 := by
  have hp := sp hl hb
  have h := ((sx hl hb i 1).mul_left (S L b)).tsum_le_tsum
    (g := fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z +
      S L b ^ 2 * normalizedTwoPoint L b z) (fun z => by
      rw [← add_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (normalizedTwoPoint_nonneg ..)
      nlinarith [mul_le_mul_of_nonneg_left (comp i z) hp.le,
        sq_nonneg (‖latticeEuclid z‖ ^ 2 - S L b)])
    (hs.add ((summable_normalizedTwoPoint hb).mul_left _))
  rw [tsum_mul_left, hs.tsum_add ((summable_normalizedTwoPoint hb).mul_left _),
    tsum_mul_left, tsum_normalizedTwoPoint hb] at h
  rw [U,Real.toNNReal_coe, div_le_iff₀ (bp hp 1)]
  norm_num [B,Nat.factorial]
  unfold twoPointMoment at hm
  apply le_of_mul_le_mul_left _ hp
  nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sq_nonneg (S L b))]

lemma stopped_second (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (h : flowS L b / entryQJ L ≤ 2) (i : Fin 6) : U L i 1 b ≤ 1 := by
  by_cases hz : b = 0
  · simp [hz,uinit L i (by decide : 1 ≤ 1)]
  have hp := sp hl hb
  have hm := spatial_moment_flow hl (pos_of_ne_zero hz) hb 2
  have hf := (div_le_iff₀ (chiReal_pos (crit hb))).mp ((div_le_iff₀ (Auxiliary519.qpos hl)).mp h)
  rw [U, Real.toNNReal_coe, div_le_one (bp hp 1)]
  refine ((sx hl hb i 1).tsum_le_tsum (fun z => mul_le_mul_of_nonneg_right (comp i z)
    (normalizedTwoPoint_nonneg ..)) hm.1).trans ?_
  change twoPointMoment L b 2 ≤ _
  rw [hm.2.2.2.2.1]
  norm_num [B,Nat.factorial,S]; linarith

-- The logarithmic loss is uniformly small on the entire walk interval.
lemma walk_small {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ≥0, t ≤ (1-entryJ L ^ (1/100:ℝ)).toNNReal →
      C * entryJ L * (1 + Real.log ((1-(t:ℝ))⁻¹)) ≤ 1/10 := by
  have a := (Auxiliary521.tendsto_j_log 0).1.const_mul C
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)),
    eventually_ge_atTop 1] with L hl hL t ht
  have hj := entryJ_pos hL
  have hj' := Auxiliary521.entryJ_lt_one hL
  have hpow : entryJ L ≤ entryJ L ^ (1/100:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hj hj'.le (by norm_num : (1/100:ℝ) ≤ 1)
  have htt : (t:ℝ) ≤ 1-entryJ L := by
    apply (NNReal.coe_le_coe.mpr ht).trans
    rw [Real.coe_toNNReal', max_le_iff]
    constructor <;> linarith
  have hlog := Real.log_le_log (by positivity : 0 < entryJ L) (show entryJ L ≤ 1-t by linarith)
  rw [Real.log_inv]
  simp only [add_zero, Real.log_inv, ← mul_assoc] at hl
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 + -Real.log (1-t) ≤ 1 + -Real.log (entryJ L))
    (mul_nonneg (by linarith) hj.le)).trans hl.le

lemma tm (hb : (b : ℝ≥0∞) < criticalIntensity L) {t : ℝ≥0} (ht : t ≤ b) :
    flowTime L t ≤ flowTime L b := by
  apply Real.log_le_log (chiReal_pos (crit ((ENNReal.coe_le_coe.mpr ht).trans_lt hb)))
  rw [chiReal_coe,chiReal_coe]
  exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne (susceptibility_mono L ht)

lemma toK (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Pt) :
    (contractedPairKernel L b (jE L) z).toReal = (interaction L ⋆ᵣ₊
      ((fun x => (twoPoint L (b : ℝ).toNNReal x).toReal) ⋆ᵣ₊
      (fun x => (twoPoint L (b : ℝ).toNNReal x).toReal))) z := by
  have ht : ∑' z, twoPoint L b z ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hb).ne
  rw [contractedPairKernel, conv_toReal (f := jE L) (fun _ => ENNReal.ofReal_ne_top) (conv_ne_top ht ht)]
  simp only [jE, ENNReal.toReal_ofReal (Bridge.interaction_nonneg ..), Real.toNNReal_coe,
    conv_toReal (twoPoint_ne_top L b) (twoPoint_ne_top L b)]

lemma stop (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) {ε : ℝ} (he : ε ≤ 1/10)
    (h : |flowG L b - 1| + |flowV L b - 1| + |flowS L b / entryQJ L - 1| ≤ ε) :
    9/10 ≤ flowG L b ∧ 1/2 ≤ flowV L b ∧ flowS L b / entryQJ L ≤ 2 ∧
    S L b ≤ 2 * xiSqReal L b := by
  have hh := abs_nonneg (flowG L b - 1)
  have hv := abs_nonneg (flowV L b - 1)
  have hs := abs_nonneg (flowS L b / entryQJ L - 1)
  refine ⟨by linarith [neg_le_abs (flowG L b - 1)], by linarith [neg_le_abs (flowV L b - 1)],
    by linarith [le_abs_self (flowS L b / entryQJ L - 1)], ?_⟩
  have a : 1/2 ≤ flowS L b / entryQJ L := by linarith [neg_le_abs (flowS L b / entryQJ L - 1)]
  have e := (le_div_iff₀ (chiReal_pos (crit hb))).mp ((le_div_iff₀ (Auxiliary519.qpos hl)).mp a)
  unfold S; linarith

end
end Auxiliary1319
end Z6
