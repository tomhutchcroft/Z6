module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry
import Z6.Proofs.TwoContactEndsPivotalBoundsAux
import Z6.Proofs.TwoContactEndsPivotalBoundsAux2
import Z6.Proofs.TwoContactEndsPivotalBoundsAux3
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.MarkedContactShortStretchMomentAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.RefinedBranchDiagramThreePointFactors

/-!
# Pivotal bounds for two contact ends

The geometry transfers an interval to either contact-to-root path. To transfer the weighted
estimate, we compare the root sums inside the witnessed interval and use the full-length event
outside it. A moment at twice the requested order controls the remaining product by
Cauchy–Schwarz. The resulting sixth volume moment is bounded by grouping three disjoint stars in a
six-vertex tree diagram.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6

open SimpleGraph TreeWitnesses Auxiliary89

private noncomputable def stretchProfile (r : ℕ) (G B n c x : ℝ) : ℝ :=
  G⁻¹ * (1 + B) ^ r * (n / x) ^ (1 / 2 : ℝ) * Real.exp (-(c * x))

private theorem stretchProfile_nonneg (r : ℕ) {G B n c x : ℝ}
    (hG : 0 < G) (hB : 0 ≤ B) (hn : 0 < n) (hx : 0 < x) :
    0 ≤ stretchProfile r G B n c x := by unfold stretchProfile; positivity

private theorem stretchProfile_anti (r : ℕ) {G B n c k m : ℝ}
    (hG : 0 < G) (hB : 0 ≤ B) (hn : 0 < n) (hc : 0 ≤ c) (hk : 0 < k) (hkm : k ≤ m) :
    stretchProfile r G B n c m ≤ stretchProfile r G B n c k := by
  have hm := hk.trans_le hkm
  unfold stretchProfile
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hn.le hk hkm) (by norm_num)
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hkm hc))

private noncomputable def weightedStretch {j : ℕ} (m : ℕ) (R n : ℝ) (r : ℕ)
    (i i' : Fin (j + 1)) : MarkTest j :=
  fun ω A u w => stretchMark m R i ω A u w * shiftedMark n r i' ω A u w

private theorem weightedStretch_eq {j : ℕ} (m : ℕ) (R n : ℝ) (r : ℕ) (i : Fin (j + 1)) :
    weightedStretch m R n r i i =
      (fun ω A u w => if stretch ω (u i) w m R then shiftedMark n r i ω A u w else 0) := by
  classical
  funext ω A u w
  by_cases h : stretch ω (u i) w m R <;> simp [weightedStretch, stretchMark, h]

private theorem measurable_weightedStretch {j : ℕ} (m : ℕ) (R n : ℝ) (r : ℕ)
    (i i' : Fin (j + 1)) (u w) :
    Measurable (fun ω => weightedStretch m R n r i i' ω (cluster ω w) u w) :=
  (measurable_stretchMark m R i u w).mul (measurable_shiftedMark n r i' u w)

private theorem marked_stretch_indicator {L : ℕ} {β : ℝ≥0} {j : ℕ} {n : ℝ} (hn : 0 < n)
    (m : ℕ) (R : ℝ) (i : Fin (j + 1)) :
    marked L β j (stretchMark m R i) ≤ ENNReal.ofReal ((1 + (m : ℝ) / n)⁻¹) *
        marked L β j (weightedStretch m R n 1 i i) := by
  rw [← marked_scale _ ENNReal.ofReal_ne_top]
  apply marked_mono
  intro C ω A u w
  classical
  by_cases h : stretch (closeAt C ω) (u i) w m R
  · simp only [weightedStretch, stretchMark, h, ite_true, one_mul, shiftedMark, pow_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).2
    simp only [one_mul]
    exact add_le_add_right (div_le_div_of_nonneg_right (show (m : ℝ) ≤ (pivotalDist (closeAt C ω) (u i) w : ℝ) by
      exact_mod_cast stretch_dist h) hn.le) _
  · simp [weightedStretch, stretchMark, h]

private theorem marked_stretch_indicator_le {L : ℕ} {β : ℝ≥0} {j : ℕ} {n : ℝ} (hn : 0 ≤ n)
    (m r : ℕ) (R : ℝ) (i : Fin (j + 1)) :
    marked L β j (stretchMark m R i) ≤ marked L β j (weightedStretch m R n r i i) := by
  apply marked_mono
  intro C ω A u w
  classical
  by_cases h : stretch (closeAt C ω) (u i) w m R
  · simp only [weightedStretch, stretchMark, h, ite_true, one_mul, shiftedMark]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  · simp [weightedStretch, stretchMark, h]

private theorem marked_cross_split {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {j : ℕ} {n : ℝ} (hn : 0 ≤ n)
    (m r : ℕ) (R : ℝ) (i i' : Fin (j + 1)) :
    marked L β j (weightedStretch m R n r i i') ≤ ENNReal.ofReal (2 ^ r) *
      (marked L β j (stretchMark m R i) +
        eSqrt (marked L β j (stretchMark m R i)) *
          eSqrt (marked L β j (markPower n (2 * r) i'))) := by
  have hsplit : marked L β j (weightedStretch m R n r i i') ≤ ENNReal.ofReal (2 ^ r) *
      (marked L β j (stretchMark m R i) +
        marked L β j (fun ω A u w => stretchMark m R i ω A u w * markPower n r i' ω A u w)) := by
    rw [← marked_add hβ (measurable_stretchMark m R i), ← marked_scale _ ENNReal.ofReal_ne_top]
    apply marked_mono
    intro C ω A u w
    classical
    by_cases h : stretch (closeAt C ω) (u i) w m R
    · simp only [weightedStretch, stretchMark, h, ite_true, one_mul, shiftedMark, markPower]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_pow] using sum_power_le r (x := 1)
        (y := (pivotalDist (closeAt C ω) (u i') w : ℝ) / n) (by positivity) (by positivity)
    · simp [weightedStretch, stretchMark, h]
  have hsq : (fun ω (A : Set Auxiliary89.Site) u w => markPower n r i' ω A u w ^ 2) =
      markPower n (2 * r) i' := by
    funext ω A u w
    simp only [markPower]
    rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, Nat.mul_comm r 2]
  refine hsplit.trans (mul_le_mul_right (add_le_add_right ?_ _) _)
  have h := marked_indicator_mul hβ (m := m) (R := R) i (markPower n r i')
    (measurable_markPower n r i')
  rwa [hsq] at h

private theorem add_real_bounds {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    {x y D : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (a * q) * D)
    (hy : y ≤ ENNReal.ofReal (b * q) * D) :
    x + y ≤ ENNReal.ofReal ((a + b) * q) * D := by
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg ha hq) (mul_nonneg hb hq), add_mul]
  exact add_le_add hx hy

private noncomputable def highCoefficient (r : ℕ) (S A b C : ℝ) : ℝ :=
  (8 ^ r + 2 ^ r) * (S + S) + 2 ^ r *
    (2 ^ r * (S + Real.sqrt (A * b * C ^ (1 / 8 : ℝ))) +
      2 ^ r * (S + Real.sqrt (A * b * C ^ (1 / 8 : ℝ))))

-- At a reduced threshold of at least eight, the short-stretch input applies on the diagonal.
private theorem marked_end_stretch_high (horder : PathOrder) {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {j r m k : ℕ} (hr : 1 ≤ r) (hk : 8 ≤ k)
    (hkm : 2 * k ≤ m) (R : ℝ) {G B n c S A b C : ℝ}
    (hG : 0 < G) (hB : 0 ≤ B) (hn : 0 < n) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hC : 0 ≤ C) (P V W : ℝ≥0∞)
    (hW : ENNReal.ofReal (G ^ 4 * B ^ 4) * W ≤ ENNReal.ofReal C)
    (hd : ∀ i : Fin (j + 1), ∀ x : ℕ, 8 ≤ x →
      marked L β j (weightedStretch x R n r i i) ≤
        ENNReal.ofReal (S * stretchProfile r G B n c x) * (eSqrt P * V ^ (1 / 8 : ℝ)))
    (hi : ∀ i : Fin (j + 1), marked L β j (weightedStretch m R n 1 i i) ≤
      ENNReal.ofReal (A * G⁻¹ * (n / (m : ℝ)) ^ (1 / 2 : ℝ) * Real.exp (-(c * m))) *
        eSqrt P * W ^ (1 / 8 : ℝ))
    (hp : ∀ i : Fin (j + 1), marked L β j (markPower n (2 * r) i) ≤
      ENNReal.ofReal (b * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) * eSqrt P * V ^ (1 / 4 : ℝ))
    (i₁ i₂ : Fin (j + 1)) :
    marked L β j (fun ω A u w => if stretch ω (u i₁) (u i₂) m R then
        shiftedPair n r i₁ i₂ ω A u w else 0) ≤
      ENNReal.ofReal (highCoefficient r S A b C * stretchProfile r G B n c k) *
        (eSqrt P * V ^ (1 / 8 : ℝ)) := by
  have hm : 8 ≤ m := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkmR : (2 : ℝ) * k ≤ m := by exact_mod_cast hkm
  have hmR : (0 : ℝ) < m := by linarith
  let q := stretchProfile r G B n c k
  let D := eSqrt P * V ^ (1 / 8 : ℝ)
  let X := Real.sqrt (A * b * C ^ (1 / 8 : ℝ))
  have hq : 0 ≤ q := stretchProfile_nonneg r hG hB hn hkR
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hIm (i : Fin (j + 1)) : marked L β j (stretchMark m R i) ≤ ENNReal.ofReal (S * q) * D :=
    (marked_stretch_indicator_le hn.le m r R i).trans ((hd i m hm).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (stretchProfile_anti r hG hB hn hc hkR (by linarith)) hS)) _))
  have hI (i : Fin (j + 1)) : marked L β j (stretchMark m R i) ≤
      ENNReal.ofReal (A * G⁻¹ * (n / (m : ℝ)) ^ (1 / 2 : ℝ) *
        Real.exp (-(c * m)) / (1 + (m : ℝ) / n)) * eSqrt P * W ^ (1 / 8 : ℝ) := by
    refine (marked_stretch_indicator hn m R i).trans ((mul_le_mul_right (hi i) _).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    simp [div_eq_mul_inv, mul_comm]
  have hcross (i i' : Fin (j + 1)) : marked L β j (weightedStretch m R n r i i') ≤
      ENNReal.ofReal ((2 ^ r * (S + X)) * q) * D := by
    have hmix := cross_factor r hr hG hB hn hkR hkmR hc hA hb hC P V W hW
    have hmix' : eSqrt (marked L β j (stretchMark m R i)) *
        eSqrt (marked L β j (markPower n (2 * r) i')) ≤ ENNReal.ofReal (X * q) * D := by
      refine (mul_le_mul' (eSqrt_mono (hI i)) (eSqrt_mono (hp i'))).trans (hmix.trans_eq ?_)
      have hgroup : X * G⁻¹ * (1 + B) ^ r * (n / (k : ℝ)) ^ (1 / 2 : ℝ) *
          Real.exp (-(c * k)) = X * q := by dsimp [q, stretchProfile]; ring
      change _ = ENNReal.ofReal (X * q) * D
      rw [hgroup, mul_assoc]
    refine (marked_cross_split hβ hn.le m r R i i').trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ r), mul_assoc]
    exact mul_le_mul_right (add_real_bounds hS hX hq (hIm i) hmix') _
  let f := weightedStretch k R n r i₁ i₁
  let g := weightedStretch k R n r i₂ i₂
  let s := weightedStretch m R n r i₁ i₂
  let t := weightedStretch m R n r i₂ i₁
  have hf := measurable_weightedStretch k R n r i₁ i₁
  have hg := measurable_weightedStretch k R n r i₂ i₂
  have hs := measurable_weightedStretch m R n r i₁ i₂
  have ht := measurable_weightedStretch m R n r i₂ i₁
  refine (marked_end_stretch_split horder L β i₁ i₂ hn.le r (m := m) (k := k) hm (by omega) (by omega) R).trans ?_
  change marked L β j (fun ω A u w =>
      ENNReal.ofReal (8 ^ r) * (f ω A u w + g ω A u w) +
      ENNReal.ofReal (2 ^ r) * ((f ω A u w + g ω A u w) + (s ω A u w + t ω A u w))) ≤ _
  have hadd : (fun ω A u w =>
      ENNReal.ofReal (8 ^ r) * (f ω A u w + g ω A u w) +
        ENNReal.ofReal (2 ^ r) * ((f ω A u w + g ω A u w) + (s ω A u w + t ω A u w))) =
      (fun ω A u w => ENNReal.ofReal ((8 : ℝ) ^ r + 2 ^ r) * (f ω A u w + g ω A u w) +
        ENNReal.ofReal (2 ^ r) * (s ω A u w + t ω A u w)) := by
    funext ω A u w
    rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul,
      mul_add (ENNReal.ofReal (2 ^ r)) (f ω A u w + g ω A u w)]
    ac_rfl
  rw [hadd, marked_add hβ (fun u w => measurable_const.mul ((hf u w).add (hg u w))),
    marked_scale _ ENNReal.ofReal_ne_top, marked_scale _ ENNReal.ofReal_ne_top,
    marked_add hβ hf, marked_add hβ hs]
  exact add_real_bounds (by positivity) (by positivity) hq
    (by
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 ^ r + 2 ^ r), mul_assoc]
      exact mul_le_mul_right (add_real_bounds hS hS hq (hd i₁ k hk) (hd i₂ k hk)) _)
    (by
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ r), mul_assoc]
      exact mul_le_mul_right
        (add_real_bounds (by positivity) (by positivity) hq (hcross i₁ i₂) (hcross i₂ i₁)) _)

private theorem small_stretch_profile (r : ℕ) {G B n c a χ k : ℝ}
    (hG : 0 < G) (hB : 0 ≤ B) (hn : 0 < n) (ha : 0 < a) (ha₂ : a ≤ 2)
    (hχ : 1 ≤ χ) (hnχ : n = G * χ / a) (hk : 0 < k) (hk₇ : k ≤ 7) (hc : c * k ≤ 1) :
    G ^ (-(1 / 2) : ℝ) * (1 + B) ^ r ≤
      (14 * Real.exp 1) * stretchProfile r G B n c k := by
  have hGk : G ≤ 14 * (n / k) := by
    rw [hnχ, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      G * (a * k) ≤ G * (2 * 7) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha₂ hk₇ hk.le (by norm_num)) hG.le
      _ ≤ 14 * (G * χ) := by nlinarith [mul_le_mul_of_nonneg_left hχ hG.le]
  have hs : Real.sqrt G ≤ 14 * Real.sqrt (n / k) := by
    calc
      _ ≤ Real.sqrt (14 * (n / k)) := Real.sqrt_le_sqrt hGk
      _ = Real.sqrt 14 * Real.sqrt (n / k) := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14), Real.sqrt_nonneg 14])
        (Real.sqrt_nonneg _)
  have hexp : 1 ≤ Real.exp 1 * Real.exp (-(c * k)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith
  have hg : G ^ (-(1 / 2) : ℝ) = G⁻¹ * Real.sqrt G := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hG]
    congr 1
    norm_num
  rw [hg, stretchProfile, ← Real.sqrt_eq_rpow]
  calc
    _ = (G⁻¹ * (1 + B) ^ r) * Real.sqrt G := by ring
    _ ≤ (G⁻¹ * (1 + B) ^ r) * (14 * Real.sqrt (n / k)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (G⁻¹ * (1 + B) ^ r) * ((14 * Real.sqrt (n / k)) *
        (Real.exp 1 * Real.exp (-(c * k)))) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hexp) (by positivity)
    _ = _ := by ring

private theorem shifted_second_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {j r : ℕ} {G B n b : ℝ}
    (hG : 0 < G) (hB : 0 ≤ B) (hn : 0 < n) (hb : 0 ≤ b)
    (P V : ℝ≥0∞) (hV : 1 ≤ V)
    (hMass : marked L β j (fun _ _ _ _ => 1) ≤ ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) * eSqrt P)
    (hP : ∀ i : Fin (j + 1), marked L β j (markPower n (2 * r) i) ≤
      ENNReal.ofReal (b * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) * eSqrt P * V ^ (1 / 4 : ℝ))
    (i : Fin (j + 1)) :
    marked L β j (shiftedMark n r i) ≤
      ENNReal.ofReal (Real.sqrt (2 ^ (2 * r) * (1 + b)) * (G ^ (-(1 / 2) : ℝ) * (1 + B) ^ r)) *
        (eSqrt P * V ^ (1 / 8 : ℝ)) := by
  let z := G ^ (-(1 / 2) : ℝ)
  let U := (1 + B) ^ (2 * r)
  let D := 2 ^ (2 * r) * (1 + b)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hU : 1 ≤ U := one_le_pow₀ (by linarith)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hV' : 1 ≤ V ^ (1 / 4 : ℝ) := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hV (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hmass' : marked L β j (fun _ _ _ _ => 1) ≤ ENNReal.ofReal (1 * (z * U)) *
      (eSqrt P * V ^ (1 / 4 : ℝ)) := by
    refine hMass.trans ?_
    rw [one_mul, ← mul_assoc]
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hz hU)) _).trans
      (le_mul_of_one_le_right' hV')
  have hp' : marked L β j (markPower n (2 * r) i) ≤ ENNReal.ofReal (b * (z * U)) *
      (eSqrt P * V ^ (1 / 4 : ℝ)) := by
    rw [← mul_assoc, ← mul_assoc b]
    exact (hP i).trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (by linarith) _) (mul_nonneg hb hz))) _) _)
  have hsecond := (marked_shifted_power hβ hn.le (2 * r) i).trans
    (mul_le_mul_right (add_real_bounds zero_le_one hb (by positivity : 0 ≤ z * U) hmass' hp') _)
  have hsecond' : marked L β j (shiftedMark n (2 * r) i) ≤
      ENNReal.ofReal (D * z * U) * eSqrt P * V ^ (1 / 4 : ℝ) := by
    refine hsecond.trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (2 * r)), ← mul_assoc]
    congr 3
    dsimp [D]
    ring
  have heq : (fun ω (A : Set Auxiliary89.Site) (u : Fin (j + 1) → Auxiliary89.Site) w =>
      eSqrt 1 * eSqrt (shiftedMark n (2 * r) i ω A u w)) = shiftedMark n r i := by
    funext ω A u w
    simp only [shiftedMark, show eSqrt 1 = 1 by simp [eSqrt], one_mul]
    rw [Nat.mul_comm 2 r, pow_mul, ENNReal.ofReal_pow (by positivity), eSqrt_pow_two]
  rw [← heq]
  refine (marked_sqrt_mul hβ _ _ (fun _ _ => measurable_const)
    (measurable_shiftedMark n (2 * r) i)).trans ((mul_le_mul' (eSqrt_mono hMass)
      (eSqrt_mono hsecond')).trans_eq ?_)
  rw [← eSqrt_mul]
  have hpair : eSqrt P * eSqrt P = P := by rw [← pow_two, eSqrt_sq]
  have hvol : (V ^ (1 / 8 : ℝ)) ^ 2 = V ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hu : ((1 + B) ^ r) ^ 2 = U := by dsimp [U]; rw [← pow_mul, Nat.mul_comm r 2]
  have hcoef : (Real.sqrt D * (z * (1 + B) ^ r)) ^ 2 = z * (D * z * U) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hD, hu]
    ring
  have hsquare : (ENNReal.ofReal (Real.sqrt D * (z * (1 + B) ^ r)) *
      (eSqrt P * V ^ (1 / 8 : ℝ))) ^ 2 =
      ENNReal.ofReal (z * (D * z * U)) * P * V ^ (1 / 4 : ℝ) := by
    rw [mul_pow, mul_pow, eSqrt_sq, hvol, ← ENNReal.ofReal_pow (by positivity), hcoef, ← mul_assoc]
  refine Eq.trans (congrArg eSqrt ?_) (eSqrt_pow_two _)
  rw [hsquare]
  change (ENNReal.ofReal z * eSqrt P) *
    (ENNReal.ofReal (D * z * U) * eSqrt P * V ^ (1 / 4 : ℝ)) = _
  calc
    _ = (ENNReal.ofReal z * ENNReal.ofReal (D * z * U)) * (eSqrt P * eSqrt P) *
        V ^ (1 / 4 : ℝ) := by ac_rfl
    _ = _ := by rw [hpair, ← ENNReal.ofReal_mul hz]

private noncomputable def lowCoefficient (r : ℕ) (b : ℝ) : ℝ :=
  2 ^ r * (2 * (Real.sqrt (2 ^ (2 * r) * (1 + b)) * (14 * Real.exp 1)))

-- Below the input threshold, bound the shifted moment using the total marked mass.
private theorem marked_end_stretch_low {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {j r m k : ℕ} (R : ℝ)
    {G B n c a χ b : ℝ} (hG : 0 < G) (hB : 0 ≤ B) (hn : 0 < n)
    (ha : 0 < a) (ha₂ : a ≤ 2) (hχ : 1 ≤ χ) (hnχ : n = G * χ / a)
    (hk : 0 < k) (hk₇ : k ≤ 7) (hc : c * (k : ℝ) ≤ 1) (hb : 0 ≤ b)
    (P V : ℝ≥0∞) (hV : 1 ≤ V)
    (hMass : marked L β j (fun _ _ _ _ => 1) ≤ ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) * eSqrt P)
    (hP : ∀ i : Fin (j + 1), marked L β j (markPower n (2 * r) i) ≤
      ENNReal.ofReal (b * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) * eSqrt P * V ^ (1 / 4 : ℝ))
    (i₁ i₂ : Fin (j + 1)) :
    marked L β j (fun ω A u w => if stretch ω (u i₁) (u i₂) m R then
        shiftedPair n r i₁ i₂ ω A u w else 0) ≤
      ENNReal.ofReal (lowCoefficient r b * stretchProfile r G B n c k) *
        (eSqrt P * V ^ (1 / 8 : ℝ)) := by
  let q := stretchProfile r G B n c k
  let X := Real.sqrt (2 ^ (2 * r) * (1 + b)) * (14 * Real.exp 1)
  let D := eSqrt P * V ^ (1 / 8 : ℝ)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 ≤ q := stretchProfile_nonneg r hG hB hn hk'
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hf (i : Fin (j + 1)) : marked L β j (shiftedMark n r i) ≤ ENNReal.ofReal (X * q) * D := by
    refine (shifted_second_bound hβ hG hB hn hb P V hV hMass hP i).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    dsimp only [X]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (small_stretch_profile r hG hB hn ha ha₂ hχ hnχ hk' (by exact_mod_cast hk₇) hc)
      (Real.sqrt_nonneg _)
  classical
  calc
    _ ≤ marked L β j (fun ω A u w => ENNReal.ofReal (2 ^ r) *
        (shiftedMark n r i₁ ω A u w + shiftedMark n r i₂ ω A u w)) := by
      apply marked_mono
      intro C ω A u w
      have h₁₂ := clusterOff_connected A.2 (u i₁).2 (u i₂).2
      have h₁w := clusterOff_connected A.2 (u i₁).2 w.2
      split_ifs
      · exact shiftedPair_le hn.le r i₁ i₂ h₁₂ h₁w
      · exact zero_le
    _ ≤ _ := by
      rw [marked_scale _ ENNReal.ofReal_ne_top, marked_add hβ (measurable_shiftedMark n r i₁)]
      change ENNReal.ofReal ((2 : ℝ) ^ r) * (marked L β j (shiftedMark n r i₁) +
        marked L β j (shiftedMark n r i₂)) ≤ ENNReal.ofReal ((2 ^ r * (2 * X)) * q) * D
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ r), mul_assoc, two_mul]
      exact mul_le_mul_right (add_real_bounds hX hX hq (hf i₁) (hf i₂)) _

set_option linter.unusedVariables false in
/-- The short-stretch bound has the same form with the explicit reduced threshold `⌈m/2⌉ - 1`. The
geometric implication is written separately inside the conjunction. The marked measure is evaluated
by exposing `C` first, summing out its volume vertex and its endpoints of the ordered contact bonds
via `attachWeight`, and keeping the exterior configuration, the contact ends in `A`, and its volume
vertex `w`. -/
theorem two_contact_ends_pivotal_bounds_of_inputs
    (h_marked_contact_pivotal_moment : ∀ (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        ∀ (j : ℕ), 1 ≤ j → ∀ i : Fin (j + 1),
          ν j (fun ω _ u w =>
              ENNReal.ofReal (((pivotalDist ω (u i) w : ℝ) / nχ) ^ r)) ≤
            ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ))
    (h_marked_contact_short_stretch_moment : ∀ (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
          ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω u v |
                p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                  p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal R
        ∀ (j : ℕ), 1 ≤ j → ∀ (i : Fin (j + 1)) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          ν j (fun ω _ u w =>
              if E ω (u i) w m R then
                ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / nχ) ^ r) else 0) ≤
            ENNReal.ofReal (C₁ * G⁻¹ * (1 + flowB L β) ^ r *
              (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) *
              Real.exp (-((β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R)))) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ))
    (h_pivotal_path_order : ∀ (ω : Bond → Bool) (u v : Fin 6 → ℤ) (huv : v ∈ cluster ω u),
    (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
      ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
    (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
      ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
        p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1))
    (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
          ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω u v |
                p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                  p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal R
        let m' (m : ℕ) := (m + 1) / 2 - 1
        (∀ (ω : Bond → Bool) (u₁ u₂ w : Fin 6 → ℤ),
          u₂ ∈ cluster ω u₁ → w ∈ cluster ω u₁ →
          pivotalDist ω u₁ u₂ ≤ pivotalDist ω u₁ w + pivotalDist ω u₂ w ∧
            ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R → E ω u₁ u₂ m R →
              E ω u₁ w (m' m) R ∨ E ω u₂ w (m' m) R) ∧
          ∀ (j : ℕ), 1 ≤ j → ∀ i₁ i₂ : Fin (j + 1),
            (ν j (fun ω _ u _ =>
                ENNReal.ofReal (((pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r)) ≤
              ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
                (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ)) ∧
            ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
              ν j (fun ω _ u _ =>
                  if E ω (u i₁) (u i₂) m R then
                    ENNReal.ofReal ((1 + (pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r) else 0) ≤
                ENNReal.ofReal (C₂ * G⁻¹ * (1 + flowB L β) ^ r *
                  (nχ / (m' m : ℝ)) ^ (1 / 2 : ℝ) *
                  Real.exp (-((β : ℝ) * a * (m' m : ℝ) / (32 * Real.sqrt R)))) *
                  (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                  (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ) := by
  obtain ⟨Cm, Lm, hmoment⟩ :=
    h_marked_contact_pivotal_moment r hr δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cb, Lb, hmoment₂⟩ :=
    h_marked_contact_pivotal_moment (2 * r) (by omega) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cs, Ls, hshort⟩ :=
    h_marked_contact_short_stretch_moment r hr δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Ca, La, hshort₁⟩ :=
    h_marked_contact_short_stretch_moment 1 (by decide) δ M c₀ K K' hδ hc₀ hc₀₁
  let A := max Ca 0 * (1 + max M 0)
  let S := max Cs 0
  let b := max Cb 0
  let U : ℝ := 1 + ((Nat.doubleFactorial 9 : ℕ) : ℝ) * 5 ^ 5
  let Ch := highCoefficient r S A b U
  let Cl := lowCoefficient r b
  refine ⟨(2 ^ r * 2) * max Cm 0, max Ch Cl, max 1 (max (max Lm Lb) (max Ls La)), ?_⟩
  intro L hL T history β hβ hs hT G χ pair Y Z z ν a nχ E m'
  have hL₀ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLm : Lm ≤ L := by omega
  have hLb : Lb ≤ L := by omega
  have hLs : Ls ≤ L := by omega
  have hLa : La ≤ L := by omega
  have hG : 0 < G := Auxiliary243.flowG_pos hL₀ hβ
  let B := flowB L β
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 1 ≤ χ := one_le_chiReal hβ'
  have hn : 0 < nχ := nχ_pos hL₀ hβ hs
  have hS : 0 ≤ S := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  constructor
  · intro ω u₁ u₂ w h₁₂ h₁w
    refine ⟨pivotal_triangle h₁₂ h₁w, ?_⟩
    intro m R hm _ hE
    exact (split_stretch h_pivotal_path_order h₁w hm hE).imp
      (stretch_mono (Nat.sub_le _ _)) (stretch_mono (Nat.sub_le _ _))
  intro j hj i₁ i₂
  let P := pairRoot L β j
  let V := normVolumeFactor L β (4 * r + 2)
  let W := normVolumeFactor L β 6
  constructor
  · let Q := ENNReal.ofReal (max Cm 0 * G ^ (-(1 / 2) : ℝ) * B ^ r) *
        eSqrt P * (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ)
    have hi (i : Fin (j + 1)) : marked L β j (markPower nχ r i) ≤ Q := by
      have h := hmoment L hLm T history β hβ hs hT j hj i
      change _ ≤ ENNReal.ofReal (Cm * G ^ (-(1 / 2) : ℝ) * B ^ r) * eSqrt P *
        (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ) at h
      exact h.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hG.le _))
          (pow_nonneg hB _))) _) _)
    refine (marked_two_end_power hβ hn.le r i₁ i₂).trans ?_
    refine (mul_le_mul_right (add_le_add (hi i₁) (hi i₂)) _).trans_eq ?_
    change _ = ENNReal.ofReal ((2 ^ r * 2) * max Cm 0 * G ^ (-(1 / 2) : ℝ) * B ^ r) *
      eSqrt P * (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ)
    have hfactor : ENNReal.ofReal ((2 ^ r * 2) * max Cm 0 * G ^ (-(1 / 2) : ℝ) * B ^ r) =
        ENNReal.ofReal (2 ^ r) * (1 + 1) *
          ENNReal.ofReal (max Cm 0 * G ^ (-(1 / 2) : ℝ) * B ^ r) := by
      rw [show (2 ^ r * 2) * max Cm 0 * G ^ (-(1 / 2) : ℝ) * B ^ r =
        (2 ^ r * 2) * (max Cm 0 * G ^ (-(1 / 2) : ℝ) * B ^ r) by ring,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 ^ r * 2 : ℝ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 ^ r : ℝ))]
      norm_num
    rw [hfactor]
    dsimp only [Q]
    ring
  intro m R hm hR
  let k := m' m
  let c := (β : ℝ) * a / (32 * Real.sqrt R)
  have hk : 0 < k := by dsimp [k, m']; omega
  have hkm : 2 * k ≤ m := by dsimp [k, m']; omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨β₀, hβ₀, hβ₀β, _⟩ := Auxiliary269.exists_entry_time hL₀ hβ hs
  have hβ₂ : (1 / 2 : ℝ) ≤ β := hβ₀.trans hβ₀β
  have ha : 0 < a := div_pos (entryJ_pos hL₀)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by linarith) (entryJ_pos hL₀))))
  have hβa : (β : ℝ) * a ≤ 1 := by
    dsimp [a]
    rw [← mul_div_assoc, div_le_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (by linarith) (entryJ_pos hL₀))))]
    linarith [Real.add_one_le_exp ((β : ℝ) * entryJ L)]
  have ha₂ : a ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hβ₂ ha.le]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hBmax : B ≤ max M 0 := by
    have hentry : 0 ≤ entryS0 L := by unfold entryS0; positivity
    exact (history.1.2.2.2 (β : ℝ) β.coe_nonneg hβ' (by linarith) hT).2.2.2.2.trans
      (le_max_left _ _)
  have hW : ENNReal.ofReal (G ^ 4 * B ^ 4) * W ≤ ENNReal.ofReal U := by
    have h := sixth_volume_factor hβ hG
    have hU' : ENNReal.ofReal U = 1 + ((Nat.doubleFactorial 9 : ℕ) : ℝ≥0∞) * 5 ^ 5 := by
      dsimp only [U]
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      simp
    rwa [hU']
  have hp (i : Fin (j + 1)) : marked L β j (markPower nχ (2 * r) i) ≤
      ENNReal.ofReal (b * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) * eSqrt P * V ^ (1 / 4 : ℝ) := by
    have h := hmoment₂ L hLb T history β hβ hs hT j hj i
    have hr' : 2 * (2 * r) + 2 = 4 * r + 2 := by omega
    simp only [hr'] at h
    change _ ≤ ENNReal.ofReal (Cb * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) * eSqrt P *
      V ^ (1 / 4 : ℝ) at h
    exact h.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hG.le _))
        (pow_nonneg hB _))) _) _)
  have hexp (x : ℕ) : -((β : ℝ) * a * (x : ℝ) / (32 * Real.sqrt R)) = -(c * (x : ℝ)) := by
    dsimp [c]
    ring
  change marked L β j (fun ω A u w => if stretch ω (u i₁) (u i₂) m R then
      shiftedPair nχ r i₁ i₂ ω A u w else 0) ≤
    ENNReal.ofReal (max Ch Cl * G⁻¹ * (1 + B) ^ r * (nχ / (k : ℝ)) ^ (1 / 2 : ℝ) *
      Real.exp (-((β : ℝ) * a * (k : ℝ) / (32 * Real.sqrt R)))) *
      eSqrt P * V ^ (1 / 8 : ℝ)
  rw [hexp, show max Ch Cl * G⁻¹ * (1 + B) ^ r * (nχ / (k : ℝ)) ^ (1 / 2 : ℝ) *
      Real.exp (-(c * (k : ℝ))) = max Ch Cl * stretchProfile r G B nχ c k by
        unfold stretchProfile; ring, mul_assoc]
  have hq := stretchProfile_nonneg r hG hB hn hk' (c := c)
  by_cases hlarge : 8 ≤ k
  · have hd (i : Fin (j + 1)) (x : ℕ) (hx : 8 ≤ x) :
        marked L β j (weightedStretch x R nχ r i i) ≤
          ENNReal.ofReal (S * stretchProfile r G B nχ c x) * (eSqrt P * V ^ (1 / 8 : ℝ)) := by
      have h := hshort L hLs T history β hβ hs hT j hj i x R hx hR
      change marked L β j (fun ω A u w => if stretch ω (u i) w x R then
          shiftedMark nχ r i ω A u w else 0) ≤
        ENNReal.ofReal (Cs * G⁻¹ * (1 + B) ^ r * (nχ / (x : ℝ)) ^ (1 / 2 : ℝ) *
          Real.exp (-((β : ℝ) * a * (x : ℝ) / (32 * Real.sqrt R)))) * eSqrt P * V ^ (1 / 8 : ℝ) at h
      rw [← weightedStretch_eq, hexp, show Cs * G⁻¹ * (1 + B) ^ r * (nχ / (x : ℝ)) ^ (1 / 2 : ℝ) *
          Real.exp (-(c * (x : ℝ))) = Cs * stretchProfile r G B nχ c x by
            unfold stretchProfile; ring, mul_assoc] at h
      exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (stretchProfile_nonneg r hG hB hn (by exact_mod_cast (show 0 < x by omega))))) _)
    have hi (i : Fin (j + 1)) : marked L β j (weightedStretch m R nχ 1 i i) ≤
        ENNReal.ofReal (A * G⁻¹ * (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) * Real.exp (-(c * m))) *
          eSqrt P * W ^ (1 / 8 : ℝ) := by
      have h := hshort₁ L hLa T history β hβ hs hT j hj i m R hm hR
      change marked L β j (fun ω A u w => if stretch ω (u i) w m R then
          shiftedMark nχ 1 i ω A u w else 0) ≤
        ENNReal.ofReal (Ca * G⁻¹ * (1 + B) ^ (1 : ℕ) * (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) *
          Real.exp (-((β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R)))) * eSqrt P * W ^ (1 / 8 : ℝ) at h
      rw [← weightedStretch_eq, hexp, pow_one] at h
      have hcoef : Ca * (1 + B) ≤ A :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
      refine h.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _)
      rw [mul_right_comm Ca G⁻¹]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hG.le)) (by positivity)) (by positivity)
    exact (marked_end_stretch_high h_pivotal_path_order hβ hr hlarge hkm R hG hB hn hc hS hA hb hU
      P V W hW hd hi hp i₁ i₂).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)) _)
  · have hk₇ : k ≤ 7 := by omega
    have hck : c * (k : ℝ) ≤ 1 := by
      have hR' : 1 ≤ Real.sqrt R := by
        simpa using Real.sqrt_le_sqrt (show 1 ≤ R by linarith)
      have hk₇' : (k : ℝ) ≤ 7 := by exact_mod_cast hk₇
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hβa hk'.le]
    exact (marked_end_stretch_low hβ (m := m) R hG hB hn ha ha₂ hχ rfl hk hk₇ hck hb P V
      (le_self_add) (marked_mass_le hL₀ hβ j) hp i₁ i₂).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)) _)

end Z6

end
