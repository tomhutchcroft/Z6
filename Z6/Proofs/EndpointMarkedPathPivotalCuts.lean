module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
import all Z6.Proofs.GenuineOpenPathSwitchingCounts
import all Z6.Proofs.PivotalShortStretchBoundAux
import all Z6.Spatial.PivotalPathSwitchingAux
import Z6.Combinatorics.PivotalOrder
import Z6.Bridge.Sharpness
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.Rerooting

import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.PivotalShortStretchBound
import Z6.Proofs.PivotalTruncatedExponentialBound
import Z6.Proofs.GhostPivotalFactorialBound
import Z6.Proofs.GhostPivotalFactorialRecursion
import Z6.Proofs.GhostHittingScoreDerivativeBound
import Z6.Evolution.ExplorationScore
import Z6.Evolution.ScoreDerivative
import Z6.Assembly.ExplorationScoreVariance
import Z6.Proofs.BetaLeFlowB
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

import all Z6.Proofs.EndpointMarkedPathPivotalCutsAux

/-! # Endpoint marked paths and cuts of pivotal bonds -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1026
open Auxiliary107 Auxiliary159 TreeWitnesses SimpleGraph
noncomputable section

variable {L n k q : ℕ} {β : ℝ≥0} {lam γ M t u C : ℝ}
private abbrev X (L : ℕ) (β : ℝ≥0) (ω : Config) (z : Site) := (pivotalDist ω 0 z : ℝ) / scale L β
private def major (k L : ℕ) (β : ℝ≥0) (ω : Config) (z : Site) :=
  1 + X L β ω z ^ k + Y L β ω ^ k

private theorem avg_add (f g : Config → Site → ℝ≥0∞)
    (hf : ∀ z, Measurable (f · z)) :
    avg L β (fun ω z => f ω z + g ω z) = avg L β f + avg L β g := by
  have hm : Measurable fun ω => ∑' z : cluster ω 0, f ω z := by
    simp_rw [tsum_subtype]
    exact Measurable.tsum fun z => (hf z).indicator (measurableSet_mem_cluster z)
  unfold avg total
  simp only [tsum_add,lintegral_add_left hm,div_eq_mul_inv,add_mul]

private theorem avg_mul (c : ℝ) (f : Config → Site → ℝ≥0∞) :
    avg L β (fun ω z => ENNReal.ofReal c * f ω z) = ENNReal.ofReal c * avg L β f := by
  unfold avg total
  simp only [ENNReal.tsum_mul_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    div_eq_mul_inv,mul_assoc]

private theorem avg_mono {f g : Config → Site → ℝ≥0∞} (h : ∀ ω z, f ω z ≤ g ω z) :
    avg L β f ≤ avg L β g :=
  ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun z : cluster ω 0 => h ω z) _

private theorem bullet_eq (hu : 0 < u) (n : ℕ) (f : Config → Site → ℝ≥0∞) :
    total L β f / (susceptibility L β * ENNReal.ofReal (u ^ n)) =
      avg L β (fun ω z => f ω z / ENNReal.ofReal (u ^ n)) := by
  unfold avg total
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hu n)).ne')]
  rw [ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.mpr (pow_pos hu n)).ne')]
  rw [mul_assoc, mul_comm (ENNReal.ofReal (u^n))⁻¹]

private theorem Y_nonneg (hζ : 0 < zetaReal L β) (ω : Config) : 0 ≤ Y L β ω :=
  div_nonneg ENNReal.toReal_nonneg hζ.le

private theorem measMajor (L k : ℕ) (β : ℝ≥0) (z : Site) :
    Measurable (fun ω => major k L β ω z) := by
  have hx : Measurable (fun ω => X L β ω z) :=
    (measurable_from_nat (f := fun x => (x : ℝ) / scale L β)).comp (pivotalDist_measurable 0 z)
  have hy : Measurable (Y L β) := measurable_encard_cluster.ennreal_toReal.div_const _
  exact (measurable_const.add (hx.pow_const k)).add (hy.pow_const k)

private theorem avg_major (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hu : 0 < scale L β) (hζ : 0 < zetaReal L β)
    (hx : avg L β (fun ω z => ENNReal.ofReal (X L β ω z ^ k)) ≤ ENNReal.ofReal C)
    {D : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hy : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
      ENNReal.ofReal D) :
    avg L β (fun ω z => ENNReal.ofReal (major k L β ω z)) ≤ ENNReal.ofReal (1+C+D) := by
  have h₁ : avg L β (fun _ _ => 1) = 1 := by
    simp only [avg,total,ENNReal.tsum_set_one]
    exact ENNReal.div_self (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β)))
      (susceptibility_lt_top hβ).ne
  have hy' : avg L β (fun ω _ => ENNReal.ofReal (Y L β ω) ^ k) ≤ ENNReal.ofReal D := by
    have he (ω : Config) : (∑' _ : cluster ω 0, ENNReal.ofReal (Y L β ω) ^ k) =
        ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal (Y L β ω) ^ k := by
      rw [← ENNReal.tsum_set_one, ← ENNReal.tsum_mul_right]; simp only [one_mul]
    unfold avg total
    simp_rw [he]
    exact hy
  have hm (z) : Measurable (fun ω => ENNReal.ofReal (X L β ω z ^ k)) :=
    (measurable_from_nat (f := fun x => ENNReal.ofReal (((x : ℝ) / scale L β) ^ k))).comp
      (pivotalDist_measurable 0 z)
  have hx' (ω z) : 0 ≤ X L β ω z ^ k := pow_nonneg (div_nonneg (Nat.cast_nonneg _) hu.le) _
  simp only [major,ENNReal.ofReal_add (add_nonneg zero_le_one (hx' _ _))
    (pow_nonneg (Y_nonneg hζ _) _),ENNReal.ofReal_add zero_le_one (hx' _ _),
    ENNReal.ofReal_pow (Y_nonneg hζ _),ENNReal.ofReal_one]
  rw [avg_add (fun ω z => 1 + ENNReal.ofReal (X L β ω z ^ k)) _ (fun z => measurable_const.add (hm z)),
    avg_add (fun _ _ => 1) _ (fun _ => measurable_const), h₁, ENNReal.ofReal_add (by positivity) hD.le,
    ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one]
  exact add_le_add (add_le_add le_rfl hx) hy'

private theorem X_bound {D : ℝ} (hD : 0 < D) (hM : 2 ≤ M)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hhalf : 1/2 ≤ (β : ℝ)) (ha : 0 < coeff L β)
    (hG : 0 < flowG L β) (hB : flowB L β ≤ M)
    (hy : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (k+1)) ≤
      ENNReal.ofReal D)
    (hp : total L β (fun ω z => ENNReal.ofReal (((β : ℝ) * coeff L β * pivotalDist ω 0 z)^k)) ≤
      ENNReal.ofReal (C * zetaReal L β ^ ((k:ℝ)/2)) * susceptibility L β *
       (1 + volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^
         (k+1))) ^ (1/2 : ℝ)) :
    avg L β (fun ω z => ENNReal.ofReal (X L β ω z ^ k)) ≤
      ENNReal.ofReal (|C| * (2*M)^k * (1+D) ^ (1/2 : ℝ)) := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hb : 0 < (β : ℝ) := by linarith
  have hm : 0 < M := by linarith
  let s := ((β : ℝ) * (flowG L β * chiReal L β))⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hv : volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^
        (k+1)) ≤ ENNReal.ofReal D := by
    refine le_trans (le_of_eq ?_) hy
    unfold volumeBiased
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    rw [normalizedVolume,ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal hω]
  have hscale : s * Real.sqrt (zetaReal L β) ≤ 2*M := by
    rw [flowB,flowV,Real.sqrt_div hζ.le,Real.sqrt_sq hχ.le] at hB
    dsimp [s]
    rw [← div_eq_inv_mul, div_mul_eq_div_div_swap, div_le_iff₀ hb]
    rw [div_div, mul_comm (chiReal L β)] at hB
    exact hB.trans (by nlinarith)
  have hc : s^k * (C * zetaReal L β ^ ((k:ℝ)/2)) ≤ |C| * (2*M)^k := by
    rw [show zetaReal L β ^ ((k:ℝ)/2) = Real.sqrt (zetaReal L β)^k by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hζ.le]; ring_nf]
    calc
      _ = C * (s * Real.sqrt (zetaReal L β))^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) hscale _)
        (by positivity) (by positivity)
  have he (ω z) : ENNReal.ofReal (X L β ω z ^ k) = ENNReal.ofReal (s^k) *
      ENNReal.ofReal (((β:ℝ)*coeff L β * pivotalDist ω 0 z)^k) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    unfold X scale s
    congr 2
    field_simp
  simp_rw [he]
  rw [avg_mul]
  have ht := (ENNReal.div_le_div_right hp (susceptibility L β))
  rw [mul_right_comm, ENNReal.mul_div_cancel_right
    (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β))) (susceptibility_lt_top hβ).ne] at ht
  refine (mul_le_mul_right ht _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤
    |C| * (2*M)^k), ← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_add zero_le_one hD.le,
    ENNReal.ofReal_one]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (ENNReal.rpow_le_rpow (add_le_add le_rfl hv)
    (by norm_num))

private def decay (a : ℝ) (k : ℕ) := (k.factorial : ℝ) / a^k
private theorem exp_bound {a x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : a / t ≤ x) (k : ℕ) :
    Real.exp (-x) ≤ decay a k * t^k := by
  have h := Real.pow_div_factorial_le_exp _ (div_pos ha ht).le k
  refine (Real.exp_le_exp.mpr (neg_le_neg hx)).trans ?_
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (by positivity)]
  have hk : 0 < (k.factorial : ℝ) := by positivity
  rw [div_pow, div_div] at h
  unfold decay
  field_simp at h ⊢
  linarith

private def stretchC (a g : ℝ) (k : ℕ) := 128 * Real.exp 1 * decay a k / g^2

private theorem decay_bound {a g c d b χ Z : ℝ} (hM : 2 ≤ M)
    (ha : 0 < a) (hg : 0 < g) (hc : 0 < c) (hd : 0 < d)
    (hb : 1/2 ≤ b) (hχ : 0 < χ) (hZ : 0 < Z)
    (hl : 0 < lam) (hl' : lam ≤ 1) (hγ : 0 < γ)
    (ht : t = lam ^ (γ/32)) (hq : t^q ≤ lam^2)
    (m n : ℕ) (hscale : χ * g * lam ≤ a * (m+8 : ℕ))
    (htaper : Real.exp (-c * a * m / Real.sqrt Z) ≤
      Real.exp (-d * M⁻¹ * lam ^ (-3 * γ/8))) :
    128 * Real.exp 1 * Real.exp (-(b * a * (m+8 : ℕ) / (8 * Real.sqrt Z))) *
      (χ / (a * (m+8 : ℕ)))^2 ≤ stretchC (d * M⁻¹ / (16*c)) g (n+5+q) * t^(n+5) := by
  have hm : 0 < M := by linarith
  have ht' : 0 < t := by rw [ht]; positivity
  have hroot := Real.sqrt_pos.mpr hZ
  have hx : d * M⁻¹ / (16*c) / t ≤ b * a * (m+8 : ℕ) / (8 * Real.sqrt Z) := by
    have hr : t⁻¹ ≤ lam ^ (-3*γ/8) := by
      rw [ht, ← Real.rpow_neg hl.le]
      exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith)
    have ht₁ := Real.exp_le_exp.mp htaper
    simp only [neg_mul,neg_div,neg_le_neg_iff] at ht₁
    have ht₂ : d*M⁻¹*t⁻¹ ≤ c*a*m / Real.sqrt Z :=
      (mul_le_mul_of_nonneg_left hr (by positivity)).trans (by simpa only [neg_mul,neg_div] using ht₁)
    rw [div_eq_mul_inv _ t, div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right ht₂ (by positivity)).trans ?_
    field_simp
    push_cast
    nlinarith
  have hratio : χ / (a * (m+8 : ℕ)) ≤ 1/(g*lam) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa [mul_assoc] using hscale
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (exp_bound (by positivity) ht' hx (n+5+q)) (by positivity))
    (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity) (by unfold decay; positivity)).trans ?_
  rw [pow_add _ (n+5)]
  unfold stretchC
  have hde : 0 < decay (d*M⁻¹/(16*c)) (n+5+q) := by unfold decay; positivity
  calc
    _ ≤ 128 * Real.exp 1 * (decay (d*M⁻¹/(16*c)) (n+5+q) * (t^(n+5) * lam^2)) *
        (1/(g*lam))^2 := by gcongr
    _ = _ := by field_simp

private def shortC (n : ℕ) (C : ℝ) := ((n:ℝ)+1) * (1+8*C) * (1+C)^(n-1)
private theorem short_est (hn : 1 ≤ n) (hC : 0 < C) (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 < u)
    (hinv : u⁻¹ ≤ C*t^4) {N : ℕ} {x : ℝ} (hx : 1 ≤ x) (hx' : (N:ℝ)/u ≤ x) (hk : n ≤ k) :
    ((shortSets n ⌊u*t^4⌋₊ N).card : ℝ) / u^n ≤ shortC n C * t^4 * x^k := by
  have h0 : 0 < x := by linarith
  have hp := pow_le_one₀ ht.le ht' (n := 4)
  have h₁ : ((⌊u*t^4⌋₊ + 8 : ℕ) : ℝ)/u ≤ (1+8*C)*t^4 := by
    have hfloor := div_le_div_of_nonneg_right (Nat.floor_le (show 0 ≤ u*t^4 by positivity)) hu.le
    rw [mul_div_cancel_left₀ _ hu.ne'] at hfloor
    push_cast
    rw [add_div,div_eq_mul_inv (8:ℝ)]
    linarith
  have h₂ : ((N+1 : ℕ) : ℝ)/u ≤ (1+C)*x := by
    push_cast
    rw [add_div,one_div]
    nlinarith
  have h := short_bound hn ⌊u*t^4⌋₊ N
  calc
    _ ≤ (((n+1 : ℕ):ℝ) * ((⌊u*t^4⌋₊+8 : ℕ):ℝ) * ((N+1 : ℕ):ℝ)^(n-1)) / u^n :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = ((n:ℝ)+1) * (((⌊u*t^4⌋₊+8 : ℕ):ℝ)/u) * (((N+1 : ℕ):ℝ)/u)^(n-1) := by
      rw [div_pow,show u^n = u^(n-1)*u by rw [← pow_succ,Nat.sub_add_cancel hn]]
      push_cast
      ring
    _ ≤ ((n:ℝ)+1) * ((1+8*C)*t^4) * ((1+C)*x)^(n-1) := by gcongr
    _ = shortC n C * t^4 * x^(n-1) := by unfold shortC; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega))
      (by unfold shortC; positivity)

private theorem point (hn : 1 ≤ n) (hC : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 < scale L β) (hζ : 0 < zetaReal L β) (hinv : (scale L β)⁻¹ ≤ C*t^4)
    (hq : 4 ≤ q) (hk : k = n+1+q) (D : ℝ) (ω : Config) (z : Site) :
    let m := ⌊scale L β * t^4⌋₊
    let N := pivotalDist ω 0 z
    let W := major k L β ω z
    let E : ℝ≥0∞ := if bad m D ω z then 1 else 0
    ((shortSets n m N).card : ℝ≥0∞) / ENNReal.ofReal (scale L β ^ n) ≤
      ENNReal.ofReal ((1+shortC n C)*t^4) * ENNReal.ofReal W ∧
    (if t⁻¹ < Y L β ω then (N.choose n : ℝ≥0∞) * ENNReal.ofReal (Y L β ω) else 0) /
      ENNReal.ofReal (scale L β ^ n) ≤ ENNReal.ofReal (t^q) * ENNReal.ofReal W ∧
    ∀ j : Pos n, ENNReal.ofReal ((num n m D ω z : ℝ)/scale L β ^ n * bonus j (Y L β ω)) ≤
      ENNReal.ofReal ((1+shortC n C)*t^3) * ENNReal.ofReal W + ENNReal.ofReal ((t⁻¹)^(n+1)) * E := by
  intro m N W E
  let x := max 1 (max (X L β ω z) (Y L β ω))
  have hx : 1 ≤ x := le_max_left _ _
  have hx' : X L β ω z ≤ x := le_sup_of_le_right (le_max_left _ _)
  have hy : Y L β ω ≤ x := le_sup_of_le_right (le_max_right _ _)
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 ≤ X L β ω z := div_nonneg (Nat.cast_nonneg _) hu.le
  have hy₁ := Y_nonneg hζ ω
  have hw : x^k ≤ W := by
    unfold x W major
    rcases max_choice 1 (max (X L β ω z) (Y L β ω)) with h|h
    · rw [h,one_pow]; linarith [pow_nonneg hx₁ k,pow_nonneg hy₁ k]
    · rw [h]
      rcases max_choice (X L β ω z) (Y L β ω) with h|h <;> rw [h] <;>
        linarith [pow_nonneg hx₁ k,pow_nonneg hy₁ k]
  have hw₀ := (pow_pos hx₀ k).trans_le hw
  have hc : 0 < shortC n C := by unfold shortC; positivity
  have hs := short_est hn hC ht ht' hu hinv hx hx' (show n ≤ k by omega)
  have hch : (N.choose n:ℝ)/scale L β ^ n ≤ x^n := by
    refine le_trans ?_ (pow_le_pow_left₀ hx₁ hx' n)
    unfold X
    rw [div_pow (pivotalDist ω 0 z : ℝ) (scale L β)]
    have hN : (N.choose n : ℝ) ≤ (N : ℝ)^n := by exact_mod_cast Nat.choose_le_pow N n
    exact div_le_div_of_nonneg_right hN (pow_pos hu n).le
  have htail (h : t⁻¹ < x) : x^(n+1) ≤ t^q * W := by
    have h₁ := (inv_lt_iff_one_lt_mul₀' ht).mp h
    calc
      _ ≤ (t*x)^q * x^(n+1) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁.le)
      _ = t^q * x^k := by rw [hk,pow_add,mul_pow]; ring
      _ ≤ _ := by gcongr
  refine ⟨?_,?_,?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hs.trans (by gcongr; linarith))
  · split
    · rename_i h
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_div_right_comm]
      exact (mul_le_mul hch hy hy₁ (by positivity)).trans (by rw [← pow_succ]; exact htail (h.trans_le hy))
    · simp
  intro j
  have hb : bonus j (Y L β ω) ≤ x := by cases j; exact hx; exact hy
  have hb₀ : 0 ≤ bonus j (Y L β ω) := by cases j; exact zero_le_one; exact hy₁
  rw [← ENNReal.ofReal_mul (by positivity)]
  by_cases h : bad m D ω z
  · rw [num,ite_eq_left h, show E = 1 from ite_eq_left h,mul_one,← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul hch hb hb₀ (by positivity)).trans ?_
    rw [← pow_succ]
    rcases lt_or_ge t⁻¹ x with h'|h'
    · refine (htail h').trans (le_add_of_le_of_nonneg ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ht.le ht' (show 3 ≤ q by omega)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))) hw₀.le
    · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ hx₀.le h' _)
  · rw [num,ite_eq_right h]
    apply le_add_of_le_of_nonneg _ zero_le
    apply ENNReal.ofReal_le_ofReal
    have h₀ : 0 ≤ (shortSets n m N).card / (scale L β ^ n) := by positivity
    rcases lt_or_ge t⁻¹ x with h'|h'
    · have hcard : (shortSets n m N).card ≤ N.choose n := by
        exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_powersetCard])
      have h'₁ := (div_le_div_of_nonneg_right (show ((shortSets n m N).card:ℝ) ≤ N.choose n by
        exact_mod_cast hcard) (pow_pos hu n).le).trans hch
      refine (mul_le_mul h'₁ hb hb₀ (by positivity)).trans ?_
      rw [← pow_succ]
      exact (htail h').trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one ht.le ht' (show 3 ≤ q by omega)).trans
          (le_mul_of_one_le_left (by positivity) (by linarith))) hw₀.le)
    · refine (mul_le_mul hs (hb.trans h') hb₀ (by positivity)).trans ?_
      rw [show shortC n C*t^4*x^k*t⁻¹ = shortC n C*t^3*x^k by field_simp]
      gcongr; linarith

private theorem path_est {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 1 ≤ n)
    (hC : 0 < C) (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 < scale L β)
    (hζ : 0 < zetaReal L β) (hinv : (scale L β)⁻¹ ≤ C*t^4)
    (hq : 4 ≤ q) (hk : k = n+1+q) (D : ℝ)
    (hW : avg L β (fun ω z => ENNReal.ofReal (major k L β ω z)) ≤ ENNReal.ofReal A)
    (he : avg L β (fun ω z => if bad ⌊scale L β*t^4⌋₊ D ω z then 1 else 0) ≤
      ENNReal.ofReal (B*t^(n+5))) (j : Pos n) :
    avg L β (fun ω z => ENNReal.ofReal ((num n ⌊scale L β*t^4⌋₊ D ω z : ℝ) /
      scale L β ^ n * bonus j (Y L β ω))) ≤ ENNReal.ofReal (((1 + shortC n C)*A + B)*t^2) := by
  have hc : 0 < shortC n C := by unfold shortC; positivity
  refine (avg_mono (fun ω z => (point hn hC ht ht' hu hζ hinv hq hk D ω z).2.2 j)).trans ?_
  rw [avg_add (fun ω z => ENNReal.ofReal ((1+shortC n C)*t^3) *
    ENNReal.ofReal (major k L β ω z)) _ (fun z => measurable_const.mul (measMajor L k β z).ennreal_ofReal),
    avg_mul,avg_mul]
  refine (add_le_add (mul_le_mul_right hW _) (mul_le_mul_right he _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hid : (t⁻¹)^(n+1) * (B*t^(n+5)) = B*t^4 := by
    rw [show n+5=n+1+4 by omega, pow_add t (n+1),inv_pow]
    field_simp
  rw [hid, mul_right_comm _ (t^3) A, add_mul _ B (t^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (show 2 ≤ 3 by decide))
    (by positivity : 0 ≤ (1+shortC n C)*A)) (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (show 2 ≤ 4 by decide))
      hB.le)

private theorem marks_eq (hn : 1 ≤ n) :
    (fun j : Fin (n+1) => if j = 0 ∨ j = Fin.last n then 1 else 0) = marks none ∧
    ∀ i : Fin (n+1), (fun j => marks (n := n) none j + (if j = i then 1 else 0)) =
      marks (some i) := by
  have h : (0 : Fin (n+1)) ≠ Fin.last n := fun he => by
    have := congrArg Fin.val he; simp at this; omega
  constructor
  · funext j
    change (if j = 0 ∨ j = Fin.last n then 1 else 0) = [0, Fin.last n].count j
    simp only [List.count_cons,List.count_nil,beq_iff_eq]
    split_ifs <;> grind
  · intro i
    funext j
    change [0, Fin.last n].count j + (if j = i then 1 else 0) =
      ([0, Fin.last n] ++ [i]).count j
    rw [List.count_append,List.count_singleton]
    simp only [beq_iff_eq, show i = j ↔ j = i from eq_comm]

end
end Auxiliary1026
open Auxiliary1026 Auxiliary159

set_option linter.unusedVariables false in
/-- The sentinels in the gap count are 0 and N+1. The endpoint-marked path is normalized by its
non-loop unit.
δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem endpoint_marked_path_pivotal_cuts_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_cycle_long_stretch_small_piece_mass : ∀ (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d ≥ (0 : ℝ), ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
          {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
          {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
        let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
          {b ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
            normalizedVolume L β (piece ω b x) < lam ^ γ ∧
              4 * m + 8 ≤ length ω u v (piece ω b x)}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let taper := Real.exp (-c * aβ * m / Real.sqrt (lam ^ γ * zetaReal L β))
        taper ≤ Real.exp (-c' * M⁻¹ * lam ^ (-3 * γ / 8)) ∧
        ∀ k : ℕ, k ≤ 1 →
          mass k ≤ ENNReal.ofReal (C * lam ^ (-d) * taper) ∧
          mass k ≤ ENNReal.ofReal (C * lam ^ P))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let short := fun N : ℕ =>
          (((Finset.Icc 1 N).powersetCard n).filter fun b =>
            let a := insert 0 (insert (N + 1) b)
            ∃ i ∈ a, ∃ j ∈ a, i < j ∧ j - i ≤ m + 8 ∧ ∀ k ∈ a, k ≤ i ∨ j ≤ k).card
        let bullet := fun (f : (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (∫⁻ ω, ∑' z : cluster ω 0, f ω z ∂percolationMeasure L β) /
            (susceptibility L β * ENNReal.ofReal (nχ ^ n))
        let cuts := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          {b : Finset Bond | b.card = n ∧ (b : Set Bond) ⊆ pivotalBonds ω 0 z}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let shortPiece := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) (b : Finset Bond) =>
          ∃ x ∈ cluster ω 0, ({e ∈ pivotalBonds ω 0 z |
            ∀ u ∈ e.1, u ∈ piece ω b x} : Set Bond).ncard < m + 8
        let stretch := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph ω).Walk 0 z, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω 0 z ∧ e₂ ∈ pivotalBonds ω 0 z ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω 0 z | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) 0 ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal (lam ^ γ * zetaReal L β)
        let a := fun j : Fin (n + 1) => if j = 0 ∨ j = Fin.last n then 1 else 0
        rawPath a < ⊤ ∧ (∀ i, rawPath (fun j => a j + (if j = i then 1 else 0)) < ⊤) ∧
        path n a (fun _ => 1) = bullet (fun ω z => (pivotalDist ω 0 z).choose n) ∧
        (∀ N : ℕ, short N ≤ (n + 1) * (m + 8) * (N + 1) ^ (n - 1)) ∧
        (∀ ω z, z ∈ cluster ω 0 → (cluster ω 0).Finite →
          {b ∈ cuts ω z | shortPiece ω z b}.ncard = short (pivotalDist ω 0 z) ∧
          ∀ b ∈ cuts ω z, ¬ shortPiece ω z b →
            (∃ x ∈ cluster ω 0, normalizedVolume L β (piece ω b x) < lam ^ γ) →
            stretch ω z) ∧
        bullet (fun ω z => short (pivotalDist ω 0 z)) ≤ ENNReal.ofReal (C * lam ^ (γ / 8)) ∧
        bullet (fun ω z => if lam ^ (-γ / 32) < normalizedVolume L β (cluster ω 0) then
          (pivotalDist ω 0 z).choose n * ENNReal.ofReal (normalizedVolume L β (cluster ω 0))
          else 0) ≤ ENNReal.ofReal (C * lam ^ P) ∧
        (let small := fun q : Fin (n + 1) → Set (Fin 6 → ℤ) =>
           if ∃ j, normalizedVolume L β (q j) < lam ^ γ then (1 : ℝ≥0∞) else 0
         path n a small ≤ ENNReal.ofReal (C * lam ^ (γ / 16)) ∧
         ∀ i, path n (fun j => a j + (if j = i then 1 else 0)) small ≤
           ENNReal.ofReal (C * lam ^ (γ / 32))) := by
  -- Assemble the two-cut stretch bound from switching, using the empty forbidden set below.
  have hrec := @ghost_pivotal_factorial_recursion_of_inputs h_switching_lemma
  have hscore := @exploration_score_of_inputs exploration_score_derivative exploration_score_variance
    (@beta_le_flowB_of_inputs exploration_score_derivative exploration_score_variance box_truncation
      (@subcritical_uniform_integrability))
  have hhit := @ghost_hitting_score_derivative_bound_of_inputs (@hscore) (@hrec)
  have hghost := @ghost_pivotal_factorial_bound_of_inputs (@hrec) (@hhit)
  have htr := pivotal_truncated_exponential_bound_of_inputs (@hghost) (@pivotal_path_order)
  have hstretch := pivotal_short_stretch_bound_of_inputs (@pivotal_path_order) h_switching_lemma htr
  clear hscore hhit hghost htr hrec
  -- One moment order controls both the cap tail and the polynomial cost of a stretch.
  obtain ⟨q,hq'⟩ := exists_nat_gt ((max P 2)/(γ/32))
  have hq₁ := (div_lt_iff₀ (by positivity : 0 < γ/32)).mp hq'
  have hqP := (le_max_left P 2).trans hq₁.le
  have hq₂ := (le_max_right P 2).trans hq₁.le
  have hq : 4 ≤ q := by
    by_contra! h
    have : (q:ℝ) < 4 := by exact_mod_cast h
    nlinarith only [this, hγ₁, hq₂]
  let k := n+1+q
  obtain ⟨C,hp⟩ := h_pivotal_volume_moment_bound k (by unfold k; omega)
  obtain ⟨D,hD,L₁,hm⟩ := h_stopped_normalized_volume_moments (k+2) δ M c₀ K K' hc₀ hc₁
  obtain ⟨g,hg,_,_,_,_,Ca,hCa,L₂,hw⟩ :=
    h_stopped_scale_window 0 (γ/8) le_rfl (by positivity) δ M c₀ K K' hc₀ hc₁
  -- Only the taper comparison is needed. Its constants are chosen before M.
  obtain ⟨c,hc,d,hd,_,_,hcyc⟩ :=
    h_cycle_long_stretch_small_piece_mass 3 le_rfl γ hγ hγ₁ P hP δ c₀ K K' hδ hc₀ hc₁
  obtain ⟨_,_,L₃,htaper⟩ := hcyc M
  by_cases hM : 2 ≤ M
  case neg =>
    exact ⟨1,one_pos,0,fun _ _ _ H => (hM H.1.2.2.1).elim⟩
  have hM' : 0 < M := by linarith only [hM]
  let A := 1 + |C| * (2*M)^k * (1+D) ^ (1/2 : ℝ) + D
  let B := stretchC (d*M⁻¹/(16*c)) g (n+5+q)
  let F := (1 + shortC n Ca)*A + B
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B stretchC decay; positivity
  have hshort : 0 < shortC n Ca := by unfold shortC; positivity
  have hFA : A ≤ F := by unfold F; nlinarith only [hB, mul_pos hshort hA]
  refine ⟨F,hA.trans_le hFA,1+⌈c₀⁻¹⌉₊+L₁+L₂+L₃,?_⟩
  intro L hL T H β hβ hs hT
  have hL' : 1 ≤ L := by omega
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    have h₀ : 0 ≤ entryS0 L := sq_nonneg _
    linarith only [hs,h₀]
  obtain ⟨hβh,_,_,hG',_,_,hinv⟩ := (hw L (by omega) T H).2.2 β hβ hhalf hT
  obtain ⟨hl,hl'⟩ := Auxiliary242.lambda_le_one hL' (by omega) H hβ hs hT
  have hb : 0 < (β:ℝ) := by linarith only [hβh]
  have hb' := NNReal.coe_pos.mp hb
  have ha : 0 < coeff L β := div_pos (entryJ_pos hL')
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb (entryJ_pos hL'))))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hG : 0 < flowG L β := lt_of_lt_of_le (by positivity) hG'
  have hu : 0 < scale L β := div_pos (mul_pos hG hχ) ha
  have hBM := (H.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hhalf hT).2.2.2.2
  have hvol (l : ℕ) (hl : l ≤ k+1) :
      volumeBiased L β (fun S => ENNReal.ofReal (normalizedVolume L β S) ^ l) ≤ ENNReal.ofReal D := by
    obtain ⟨_,hbound,he⟩ := hm L (by omega) T H β hβ hs hT (l+1) (by omega) (by omega)
    exact he.le.trans (ENNReal.ofReal_le_ofReal hbound)
  have hp' := hp L hL' β hb' ∅ 0 hβ
  have off : clusterOff ∅ = cluster := funext fun ω => funext (empty_off ω)
  rw [off] at hp'
  simp only [empty_close] at hp'
  have hx := X_bound hD hM hβ hβh ha hG hBM (hvol (k+1) le_rfl) hp'
  have hW : avg L β (fun ω z => ENNReal.ofReal (major k L β ω z)) ≤ ENNReal.ofReal A :=
    avg_major hβ hu hζ hx hD (by positivity) (hvol k (by omega))
  let l := flowLambda L β
  -- In units of t the gap scale is t^4 and the additional mark is capped at 1/t.
  let t := l ^ (γ/32)
  have ht : 0 < t := Real.rpow_pos_of_pos hl _
  have ht' : t ≤ 1 := Real.rpow_le_one hl.le hl' (by positivity)
  have htq : t^q ≤ l^P ∧ t^q ≤ l^(2:ℕ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le,mul_comm (γ/32), ← Real.rpow_natCast l 2]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge hl hl' hqP,
      Real.rpow_le_rpow_of_exponent_ge hl hl' (by simpa using hq₂)⟩
  have ht₄ : l^(γ/8) = t^4 := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le]; congr 1; norm_num; ring
  have ht₂ : l^(γ/16) = t^2 := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le]; congr 1; norm_num; ring
  have hi : (scale L β)⁻¹ ≤ Ca*t^4 := by
    rw [← ht₄]
    exact le_trans (le_add_of_nonneg_right (by positivity)) hinv
  let m := ⌊scale L β * t^4⌋₊
  let Z := l^γ * zetaReal L β
  -- A long piece gives a stretch of length m+8, even when m is small.
  have he : avg L β (fun ω z => if bad m Z ω z then 1 else 0) ≤ ENNReal.ofReal (B*t^(n+5)) := by
    by_cases hz : 2 ≤ Z
    · have hst := hstretch L hL' β hb' ∅ 0 (m+8) Z (by omega) hz
      rw [off] at hst
      simp only [empty_close] at hst
      simp only [bad,hz,true_and]
      refine hst.trans ?_
      have hscale : chiReal L β * g * l ≤ coeff L β * (m+8 : ℕ) := by
        have hfloor : scale L β * l^(γ/8) ≤ ((m+8 : ℕ):ℝ) := by
          rw [ht₄]
          have h : scale L β * t^4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
          push_cast
          linarith only [h]
        have hl₁ : l ≤ l^(0.287:ℝ) * l^(γ/8) := by
          rw [← Real.rpow_add hl]
          nth_rw 1 [← Real.rpow_one l]
          exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith only [hγ₁])
        calc
          _ ≤ chiReal L β * g * (l^(0.287:ℝ) * l^(γ/8)) := by gcongr
          _ = chiReal L β * (g * l^(0.287:ℝ)) * l^(γ/8) := by ring
          _ ≤ chiReal L β * flowG L β * l^(γ/8) := by gcongr
          _ = coeff L β * (scale L β * l^(γ/8)) := by unfold scale; field_simp
          _ ≤ _ := by gcongr
      have htaper' := (htaper L (by omega) T H β hβ hs hT).1
      have ht₄' : flowLambda L β ^ (γ/8) = t^4 := ht₄
      rw [ht₄'] at htaper'
      have hz' : 0 < Z := by linarith only [hz]
      have had : 0 < coeff L β * ((m+8 : ℕ):ℝ) := by positivity
      erw [← chi_eq hβ, ← ENNReal.ofReal_div_of_pos had,
        ← ENNReal.ofReal_pow (div_pos hχ had).le,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (decay_bound hM ha hg hc hd hβh hχ hz' hl hl'
        hγ rfl htq.2 m n hscale htaper')
    · simp [avg,total,bad,hz]
  have hsw : Switch L β := fun R hR G hG => ((h_switching_lemma L hL' β hb' hβ).1 R hR G hG).2
  have hbase := base hsw hβ ha hG n
  intro pathFn rawFn u lam m' short bullet cutSets pieces sp st a
  have hm' : m' = m := by change ⌊scale L β * l^(γ/8)⌋₊ = _; rw [ht₄]
  have heq : a = marks none := (marks_eq hn).1
  have hmark (i : Fin (n+1)) : (fun j => a j + (if j = i then 1 else 0)) = marks (some i) := by
    rw [heq]; exact (marks_eq hn).2 _
  refine ⟨by rw [heq]; exact hbase.1, fun i => ?_, ?_, short_bound hn m', ?_, ?_, ?_, ?_⟩
  · rw [hmark]; exact hbase.2.1 i
  · rw [heq]; exact hbase.2.2
  · intro ω z hz hfin
    obtain ⟨p,hp₀⟩ := (Auxiliary108.reachable_cluster.mpr hz).exists_isPath
    obtain ⟨R⟩ := ranking hz p
    exact ⟨R.count hp₀ n m', fun b hb₀ h hsmall =>
      (long_piece hζ hz hfin hb₀ h hsmall).2 m' (by omega)⟩
  · change total L β (fun ω z => short (pivotalDist ω 0 z)) /
      (susceptibility L β * ENNReal.ofReal (scale L β ^ n)) ≤ _
    unfold short
    rw [hm',ht₄,bullet_eq hu]
    refine (avg_mono (fun ω z => (point hn hCa ht ht' hu hζ hi hq rfl Z ω z).1)).trans ?_
    rw [avg_mul]
    refine (mul_le_mul_right hW _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),mul_right_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le)
      (by positivity))
  · change total L β (fun ω z => if lam^(-γ/32) < Y L β ω then
        (pivotalDist ω 0 z).choose n * ENNReal.ofReal (Y L β ω) else 0) /
      (susceptibility L β * ENNReal.ofReal (scale L β ^ n)) ≤ _
    have htneg : lam^(-γ/32) = t⁻¹ := by rw [neg_div,Real.rpow_neg hl.le]
    rw [htneg,bullet_eq hu]
    refine (avg_mono (fun ω z => (point hn hCa ht ht' hu hζ hi hq rfl Z ω z).2.1)).trans ?_
    rw [avg_mul]
    refine (mul_le_mul_right hW _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hFA htq.1 (by positivity) (hA.trans_le hFA).le)
  · intro test
    have hh (j : Pos n) : pathFn n (marks j) test ≤ ENNReal.ofReal (F*t^2) :=
      (tested_bound hsw hβ ha hG (l^γ) j m).trans
        (path_est hA hB hn hCa ht ht' hu hζ hi hq rfl Z hW he j)
    constructor
    · rw [heq,ht₂]; exact hh none
    · intro i
      rw [hmark]
      exact (hh (some i)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right ht.le ht' : t^2 ≤ t) (hA.trans_le hFA).le))

end Z6
