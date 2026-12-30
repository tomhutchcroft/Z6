module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsOnHistoryAux
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsOnHistoryAux2
import all Z6.Proofs.VolumeWeightedTwoEndDeficitBound
import Z6.Proofs.SecondTwoEndDeficitPairMeanAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux
import Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.SwitchingLemma
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import all Z6.Proofs.JoiningPairRateMoment
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5

/-! # Two-end deficits and path chords on a coarse history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory
noncomputable section

private def eps : ℝ := 1 / 16000

private theorem md_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hGc : c₀ ≤ flowG L β)
    (m : ℕ+) (hm : m = 1 ∨ m = 2) (A F : Set Site)
    (hdis : Disjoint A F) (hA : A.Nonempty) (hF : F.Nonempty) :
    Auxiliary536.pairDeficit L β m A F ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := by
  have hG := hc₀.trans_le hGc
  have hsup (A : Finset Site) (r : ℕ+) (hr : r = 1 ∨ r = 2) :
      attachRate L β r A ≤ c₀⁻¹ := by
    by_cases ha : A.Nonempty
    · have h := first_second_attach_rate_bounds_of_inputs
        (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hβ A ha
      refine le_trans ?_ (inv_anti₀ hc₀ hGc)
      rcases hr with rfl | rfl
      · exact h.1
      · exact h.2.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
      simp only [attachRate, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, div_zero]
      positivity
  refine Auxiliary1298.lift_le m (fun _ _ => ENNReal.ofReal (c₀⁻¹ ^ 2))
    (fun A F _ _ _ => Auxiliary533.pair_le hL hβ A F m hm) (fun A F => ?_) A F hdis hA hF
  rw [sq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (hsup A 1 (Or.inl rfl)) (hsup F m hm)
    (Auxiliary1298.rate_nonneg hG F _) (by positivity))

private theorem second_mean_bound {L J : ℕ} {β : ℝ≥0} {Cmom Cpiv : ℕ → ℝ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ P j : ℝ} (hc₀ : 0 < c₀) (hGc : c₀ ≤ flowG L β)
    (hP : 0 ≤ P) (hj : 0 < j) (hj₁ : j ≤ 1)
    (hm : MomentBounds L β J Cmom Cpiv) (k : ℕ) (hk : 1 ≤ eps * (k : ℝ)) (hJ : k + 2 ≤ J)
    (hfirst : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (P * j ^ (1 - eps))) :
    pair L β (Auxiliary536.pairDeficit L β 2) ≤
      ENNReal.ofReal ((2 * P + |Cmom (k + 2)| * c₀⁻¹ ^ 2) * j ^ (1 - 2 * eps)) := by
  have hG := hc₀.trans_le hGc
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb)
  let t := j ^ (-eps)
  let V := |Cmom (k + 2)|
  have ht : 0 < t := Real.rpow_pos_of_pos hj _
  have hV : (volumeMoment L β (k + 2)).toReal ≤ V * (chiReal L β * zetaReal L β ^ (k + 1)) := by
    have h := hm.volume (k + 2) (by omega) hJ
    rw [show k + 2 - 1 = k + 1 by omega] at h
    exact ((div_le_iff₀ (mul_pos hχ (pow_pos hζ _))).mp h).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  let B := V * (flowG L β ^ 2)⁻¹ * t ^ (-(k : ℤ))
  have hpt (A F : Set Site) :
      Auxiliary536.pairDeficit L β 2 A F ≤ ENNReal.ofReal (2 * t) * Auxiliary536.pairDeficit L β 1 A F + ENNReal.ofReal B := by
    by_cases ha : A.Finite
    · by_cases hf : F.Finite
      · obtain ⟨A', rfl⟩ := ha.exists_finset_coe
        obtain ⟨F', rfl⟩ := hf.exists_finset_coe
        simp only [Auxiliary536.pairDeficit, finLift_coe]
        by_cases hA : A'.Nonempty
        · by_cases hF : F'.Nonempty
          · refine (ENNReal.ofReal_le_ofReal
              (Auxiliary534.clock_pair_bound hβ hζ A' F' hA hF t ht k V (abs_nonneg _) hV)).trans ?_
            refine ENNReal.ofReal_add_le.trans ?_
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t)]
          · simp [Finset.not_nonempty_iff_eq_empty.mp hF, clockPairDeficit]
        · simp [Finset.not_nonempty_iff_eq_empty.mp hA, clockPairDeficit]
      · simp [Auxiliary536.pairDeficit, finLift, hf]
    · simp [Auxiliary536.pairDeficit, finLift, ha]
  have hmono : pair L β (Auxiliary536.pairDeficit L β 2) ≤ pair L β (fun A F =>
      ENNReal.ofReal (2 * t) * Auxiliary536.pairDeficit L β 1 A F + ENNReal.ofReal B * 1) := by
    unfold pair
    exact Auxiliary282.pairE_mono_on fun ω F _ _ => by simpa only [mul_one] using hpt (cluster ω 0) F
  have hone : pair L β (fun _ _ => 1) ≤ 1 := Auxiliary2963.pair_one_le hL hβ
  refine hmono.trans ?_
  rw [pair_add hβ, pair_mul _ _ _ ENNReal.ofReal_ne_top, pair_mul _ _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hfirst _) (mul_le_mul_right hone _)).trans ?_
  rw [mul_one, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t),
    ← ENNReal.ofReal_add (by positivity) (by unfold B V; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hfirstterm : 2 * t * (P * j ^ (1 - eps)) = 2 * P * j ^ (1 - 2 * eps) := by
    dsimp only [t]
    rw [mul_mul_mul_comm, ← Real.rpow_add hj]
    congr 2
    ring
  rw [hfirstterm, add_mul]
  apply add_le_add_right
  unfold B V t
  rw [← Real.rpow_intCast, ← Real.rpow_mul hj.le,
    show -eps * (↑(-(k : ℤ)) : ℝ) = eps * (k : ℝ) by push_cast; ring,
    ← inv_pow]
  refine mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc₀ hGc) _)
      (abs_nonneg _))
    (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by unfold eps at *; linarith))
    (by positivity) (by positivity)

private theorem capped_pair_cs {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ C₀ D j : ℝ} (hc₀ : 0 < c₀) (hG : c₀ ≤ flowG L β)
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hj : 0 < j) (hj₁ : j ≤ 1)
    (hY : pair L β (fun A F => Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A F ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)))
    (m : ℕ+) (hm : m = 1 ∨ m = 2)
    (hmean : pair L β (Auxiliary536.pairDeficit L β m) ≤ ENNReal.ofReal (D * j ^ (1 - 2 * eps))) :
    let Y := Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β))
    let K := (c₀⁻¹ ^ 2 * C₀ * D) ^ (1 / 2 : ℝ)
    ENNReal.ofReal (j ^ (-eps)) * pair L β (fun A F => Y A F * Auxiliary536.pairDeficit L β m A F) ≤
      ENNReal.ofReal (K * j ^ (1 + 1 / 1000 : ℝ)) := by
  intro Y K
  let W := ENNReal.ofReal (c₀⁻¹ ^ 2)
  let d := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hX : pair L β (fun A F => Y A F ^ 2 * W) ≤
      ENNReal.ofReal (c₀⁻¹ ^ 2 * (C₀ * j ^ (1 + 1 / 250 : ℝ))) := by
    simp only [mul_comm _ W, pair_mul _ _ W ENNReal.ofReal_ne_top, W,
      ENNReal.ofReal_mul (by positivity : 0 ≤ c₀⁻¹ ^ 2)]
    exact mul_le_mul_right hY _
  have h := Auxiliary1298.weighted_cs hβ d Y (fun _ _ => W) (Auxiliary536.pairDeficit L β m)
      (fun _ _ => ENNReal.ofReal_ne_top) (md_le hL hβ hc₀ hG m hm)
      (hX.trans_lt ENNReal.ofReal_lt_top).ne (hmean.trans_lt ENNReal.ofReal_lt_top).ne
  refine (mul_le_mul_right (h.trans (ENNReal.rpow_le_rpow (mul_le_mul' hX hmean)
    (by norm_num : (0 : ℝ) ≤ 1 / 2))) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (c₀⁻¹ ^ 2 * (C₀ * j ^ (1 + 1 / 250 : ℝ)) * (D * j ^ (1 - 2 * eps))) =
      (c₀⁻¹ ^ 2 * C₀ * D) * j ^ ((1 + 1 / 250) + (1 - 2 * eps)) := by
    rw [Real.rpow_add hj (1 + 1 / 250) (1 - 2 * eps)]
    ring
  rw [he, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hj.le, mul_left_comm,
    ← Real.rpow_add hj]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj₁
    (by norm_num [eps])) (by positivity)

private theorem tail_excess_le {j : ℝ} (hj : 0 < j) (k : ℕ)
    (u v y B : ℝ≥0∞) :
    Auxiliary1298.excess (ENNReal.ofReal (j ^ (-eps))) B (u + v) y ≤
      B * (y ^ 2 + ENNReal.ofReal (j ^ (eps * k)) * 2 ^ (k + 2) *
        (u ^ (k + 2) + v ^ (k + 2))) := by
  unfold Auxiliary1298.excess
  split_ifs with h
  · let T := ENNReal.ofReal (j ^ (eps * k))
    have he : ENNReal.ofReal (j ^ (-eps)) ^ k * T = 1 := by
      unfold T
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hj.le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hj,
        show -eps * k + eps * k = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have h1 : 1 ≤ (u + v) ^ k * T := he ▸
      mul_le_mul_left (pow_le_pow_left₀ zero_le h.le k) T
    have h2 : (u + v) ^ 2 ≤ T * (u + v) ^ (k + 2) := by
      refine (le_mul_of_one_le_right zero_le h1).trans_eq ?_
      rw [pow_add]
      ring
    let M := max u v
    have h3 : u + v ≤ 2 * M := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have h4 : M ^ (k + 2) ≤ u ^ (k + 2) + v ^ (k + 2) := by
      rw [(show Monotone (fun x : ℝ≥0∞ => x ^ (k + 2)) from
        fun _ _ h => pow_le_pow_left₀ zero_le h _).map_max]
      exact max_le le_self_add le_add_self
    rw [mul_comm _ B]
    refine mul_le_mul_right ((Auxiliary416.mul_le_sq_add_sq _ _).trans ?_) _
    rw [add_comm ((u + v) ^ 2)]
    refine add_le_add_right ?_ (y ^ 2)
    exact h2.trans ((mul_le_mul_right (pow_le_pow_left₀ zero_le h3 _) _).trans (by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_right h4 _))
  · exact zero_le

private theorem weighted_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ C₀ D V j : ℝ} (hc₀ : 0 < c₀) (hG : c₀ ≤ flowG L β)
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hV : 0 ≤ V) (hj : 0 < j) (hj₁ : j ≤ 1)
    (k : ℕ) (hk : 1 + 1 / 1000 ≤ eps * (k : ℝ))
    (hY : pair L β (fun A F => Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A F ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)))
    (hvol : pair L β (fun A F => vol L β A ^ (k + 2) + vol L β F ^ (k + 2)) ≤ ENNReal.ofReal V)
    (h₁ : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (D * j ^ (1 - 2 * eps)))
    (h₂ : pair L β (Auxiliary536.pairDeficit L β 2) ≤ ENNReal.ofReal (D * j ^ (1 - 2 * eps))) :
    let K := (c₀⁻¹ ^ 2 * C₀ * D) ^ (1 / 2 : ℝ)
    pair L β (Auxiliary536.weightedPair L β) ≤
      ENNReal.ofReal ((3 * K + c₀⁻¹ ^ 2 * (C₀ + 2 ^ (k + 2) * V)) * j ^ (1 + 1 / 1000 : ℝ)) := by
  intro K
  let Y := Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β))
  let t := ENNReal.ofReal (j ^ (-eps))
  let B := ENNReal.ofReal (c₀⁻¹ ^ 2)
  let T := ENNReal.ofReal (j ^ (eps * k)) * 2 ^ (k + 2)
  have hT : T ≠ ⊤ := by unfold T; finiteness
  have ht : 1 ≤ t := ENNReal.one_le_ofReal.mpr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁ (by norm_num [eps]))
  let Q := ENNReal.ofReal (K * j ^ (1 + 1 / 1000 : ℝ))
  have hm1 : t * pair L β (fun A F => Y A F * Auxiliary536.pairDeficit L β 1 A F) ≤ Q :=
    capped_pair_cs hL hβ hc₀ hG hC₀ hD hj hj₁ hY 1 (Or.inl rfl) h₁
  have hm2 : t * pair L β (fun A F => Y A F * Auxiliary536.pairDeficit L β 2 A F) ≤ Q :=
    capped_pair_cs hL hβ hc₀ hG hC₀ hD hj hj₁ hY 2 (Or.inr rfl) h₂
  let E (A F : Set Site) := Auxiliary1298.excess t B (vol L β A + vol L β F) (Y A F)
  have hpt : pair L β (Auxiliary536.weightedPair L β) ≤ pair L β (fun A F =>
      t * (Y A F * Auxiliary536.pairDeficit L β 1 A F) + t * (Y A F * Auxiliary536.pairDeficit L β 2 A F) +
      t * (Y A F * Auxiliary536.pairDeficit L β 1 A F) + E A F) := by
    unfold pair
    refine Auxiliary282.pairE_mono_on fun ω F hF hne => ?_
    let A := cluster ω 0
    have hFn : F.Nonempty := by
      obtain ⟨x, rfl⟩ := hF
      exact ⟨x, mem_cluster_self ω x⟩
    have ha := md_le hL hβ hc₀ hG 1 (Or.inl rfl) A F
      (Auxiliary282.pair_disjoint ω F hF hne) ⟨0, mem_cluster_self ω 0⟩ hFn
    have hz : ENNReal.ofReal (normalizedVolume L β A) + ENNReal.ofReal (normalizedVolume L β F) ≤
        vol L β A + vol L β F := add_le_add (Auxiliary1298.volume_le hβ A) (Auxiliary1298.volume_le hβ F)
    exact Auxiliary1298.cap_point ht hz ha
  have htail : pair L β E ≤ ENNReal.ofReal
      (c₀⁻¹ ^ 2 * (C₀ + 2 ^ (k + 2) * V) * j ^ (1 + 1 / 1000 : ℝ)) := by
    have hmono : pair L β E ≤ pair L β (fun A F => B * (Y A F ^ 2 +
        T * (vol L β A ^ (k + 2) + vol L β F ^ (k + 2)))) := by
      unfold pair
      exact Auxiliary282.pairE_mono_on fun _ F _ _ => tail_excess_le hj k _ _ (Y _ F) B
    refine hmono.trans ?_
    rw [pair_mul _ _ _ ENNReal.ofReal_ne_top, pair_add hβ, pair_mul _ _ _ hT]
    refine (mul_le_mul_right (add_le_add hY (mul_le_mul_right hvol _)) _).trans ?_
    dsimp only [B, T]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ c₀⁻¹ ^ 2 * (C₀ * j ^ (1 + 1 / 1000 : ℝ) +
          j ^ (1 + 1 / 1000 : ℝ) * 2 ^ (k + 2) * V) := by
        have hy := Real.rpow_le_rpow_of_exponent_ge hj hj₁
          (by norm_num : (1 + 1 / 1000 : ℝ) ≤ 1 + 1 / 250)
        have hv := Real.rpow_le_rpow_of_exponent_ge hj hj₁ hk
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hy hC₀)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) hV))
          (sq_nonneg _)
      _ = _ := by ring
  refine hpt.trans ?_
  simp only [pair_add hβ, pair_mul _ _ t ENNReal.ofReal_ne_top]
  refine (add_le_add (add_le_add (add_le_add hm1 hm2) hm1) htail).trans_eq ?_
  have hK : 0 ≤ K := by unfold K; positivity
  unfold Q
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory

end Z6
