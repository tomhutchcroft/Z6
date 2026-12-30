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
import all Z6.Proofs.PairNormalizedContactMoment
import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Assembly.ShapeScoreWeighted
import Z6.Assembly.ExplorationScores
import Z6.Assembly.MomentGenerator
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.NormalizedAttachmentPairRowTail
import Z6.Proofs.NormalizedAttachmentPairRowTailAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux

/-! # Attachment shell and pair-row tails on a history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace AttachmentShellAndPairRowTailsOnHistoryV2Plain

-- The intensity bound is available at the evaluation point.
private theorem rate_moment (j : ℕ) (hj : 1 ≤ j) :
    ∃ C₁ : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      1 / 2 ≤ (β : ℝ) →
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
      pair (fun A C => Y A C ^ j) ≤
        ENNReal.ofReal (C₁ * flowB L β ^ j) *
          (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cw, hCw⟩ := shape_score_weighted (4 * j) (by omega)
  obtain ⟨Cs, _, _, hCs⟩ := exploration_scores (2 * j) (by omega)
  let Dw := ENNReal.ofReal (max Cw 0 * (5 : ℝ) ^ (2 * j))
  let Ds := ENNReal.ofReal (max Cs 0 * (5 : ℝ) ^ (2 * j))
  let c := (2 * (1 + Ds)) ^ (1 / 2 : ℝ)
  let e := (2 : ℝ≥0∞) ^ (2 * j + 1) * Dw
  let q := ENNReal.ofReal ((2 : ℝ) ^ (j - 1))
  let C := q * (c + (e + (1 + c)))
  have hCtop : C ≠ ⊤ := by
    dsimp [C, c, e, q, Dw, Ds]
    finiteness
  refine ⟨C.toReal, ?_⟩
  intro L hL₁ β hβ hbl G χ pair Y Z z
  have hb : 0 < (β : ℝ) := by linarith
  have hb₅ := Auxiliary84.beta_factor_le hbl
  have hG := Auxiliary226.flow_pos hL₁ hβ
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hζ := Auxiliary214.zetaReal_pos' hβ
  obtain ⟨_, hmean, hleft, hright, _⟩ := moment_generator hL₁ hβ
  let N := ENNReal.ofReal (G * χ ^ 2)
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  have hNt : N ≠ ⊤ := ENNReal.ofReal_ne_top
  change Auxiliary415.pairNum L β (fun A B => Y A B ^ j) / N ≤ _
  let P (F : Set Site → Set Site → ℝ≥0∞) := Auxiliary415.pairNum L β F / N
  have hPadd (f g : Set Site → Set Site → ℝ≥0∞) :
      P (fun A B => f A B + g A B) = P f + P g := by
    simp only [P, Auxiliary415.pairNum_add hβ, ENNReal.add_div]
  have hPmul (d : ℝ≥0∞) (hd : d ≠ ⊤) (f : Set Site → Set Site → ℝ≥0∞) :
      P (fun A B => d * f A B) = d * P f := by
    simp only [P, Auxiliary415.pairNum_const_mul hd, mul_div_assoc]
  let d (A : Set Site) := ENNReal.ofReal (finLift (attachRate L β 1) A)
  obtain ⟨hdmean, hdweighted⟩ := Auxiliary84.attachment_marginal_bounds hβ hG hL₁ hmean
  have hmass : Auxiliary415.pairNum L β (fun _ _ => 1) = N := by
    have hm : Auxiliary415.pairNum L β (fun _ _ => 1) = N * volumeBiased L β (fun A => d A * 1) :=
      hleft (fun _ => 1)
    simp only [mul_one] at hm
    rwa [hdmean, mul_one] at hm
  have hPone : P (fun _ _ => 1) = 1 := by
    simp only [P]
    rw [hmass, ENNReal.div_self hN0 hNt]
  let p (A : Set Site) := scaledScore L β ∅ A ^ j
  let g (A B : Set Site) := finLift (fun U => dampedScore j L β U B) A
  let S := (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ)
  have hS : 1 ≤ S := by
    simpa only [one_mul] using mul_le_mul'
      (ENNReal.one_le_rpow (le_self_add : 1 ≤ 1 + eta1 L β) (by norm_num : (0 : ℝ) < 1 / 2))
      (ENNReal.one_le_rpow (le_self_add : 1 ≤ 1 + z (2 * j + 1)) (by norm_num : (0 : ℝ) < 1 / 2))

  -- The full-space shape score is controlled by the second pair marginal.
  have hraw : (∫⁻ ω, ENNReal.ofReal (|shapeScore L β ∅ (cluster ω 0)| ^ (4 * j))
      ∂percolationMeasure L β) ≤ Ds * volumeMoment L β (2 * j) := by
    have h := hCs L β hb ∅ 0
    simp only [Real.toNNReal_coe, clusterOff_empty, show 2 * (2 * j) = 4 * j by omega,
      offMoment] at h
    refine (le_of_eq (lintegral_congr fun ω => ?_)).trans
      (h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    · rw [shapeScore_eq L β ∅ (mem_cluster_self ω 0), siteScore]
      simp only [clusterOff_empty]
    · calc
        _ ≤ max Cs 0 * (1 + ((β : ℝ) ^ 2)⁻¹) ^ (2 * j) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max Cs 0 * (5 : ℝ) ^ (2 * j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb₅ _) (le_max_right _ _)
  have hscaled : (∫⁻ ω, scaledScore L β ∅ (cluster ω 0) ^ (4 * j)
      ∂percolationMeasure L β) ≤
      Ds * (volumeMoment L β (2 * j) / ENNReal.ofReal (zetaReal L β) ^ (2 * j)) := by
    have he : scoreScale L β ^ (4 * j) = ENNReal.ofReal (zetaReal L β) ^ (2 * j) := by
      rw [← scoreScale_sq hβ, ← pow_mul, show 2 * (2 * j) = 4 * j by omega]
    simp_rw [scaledScore_pow, he, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne')), ← mul_assoc]
    exact mul_le_mul_left hraw _
  have hp₂ : volumeBiased L β (fun A => p A ^ 2) ≤ (1 + Ds) * (1 + z (2 * j + 1)) := by
    simpa only [p, z, Z, Nat.add_sub_cancel, relativeVolume] using
      Auxiliary84.volumeBiased_scaled_score_sq hβ j hj (scaledScore L β ∅) Ds hscaled
  have hMarg (f : Set Site → ℝ≥0∞)
      (hf : ∀ x A, f ((· + x) '' A) = f A)
      (hfs : volumeBiased L β (fun A => f A ^ 2) ≤ (1 + Ds) * (1 + z (2 * j + 1))) :
      P (fun _ B => f B) ≤ c * S := by
    have hm : Auxiliary415.pairNum L β (fun _ B => f B) =
        N * volumeBiased L β (fun A => d A * f A) := hright f hf
    simp only [P]
    rw [hm, Auxiliary415.mul_div_cancel_left_ennreal _ hN0 hNt]
    refine (hdweighted f).trans ?_
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    calc
      _ ≤ (2 * (1 + eta1 L β)) ^ (1 / 2 : ℝ) *
          ((1 + Ds) * (1 + z (2 * j + 1))) ^ (1 / 2 : ℝ) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hfs hh) _
      _ = _ := by
        simp only [c, S, ENNReal.mul_rpow_of_nonneg _ _ hh]
        ac_rfl
  have hp : P (fun _ B => p B) ≤ c * S :=
    hMarg p (fun x A => by simp only [p, scaledScore, shapeScore_shift L β x A]) hp₂
  have hvolume : P (fun _ B => Z B ^ j) ≤ c * S := by
    apply hMarg _ (Auxiliary416.Z_shift_inv (zetaReal L β) j)
    simp_rw [← pow_mul, show j * 2 = 2 * j by omega]
    change z (2 * j + 1) ≤ _
    calc
      _ ≤ 1 + z (2 * j + 1) := le_add_self
      _ = 1 * (1 + z (2 * j + 1)) := by rw [one_mul]
      _ ≤ _ := mul_le_mul_left le_self_add _

  -- On exposing the root cluster, the other score is taken under the deleted law.
  have hg : P (fun A B => g A B) ≤ e := by
    have hbound : Auxiliary415.pairNum L β g ≤ e * Auxiliary415.pairNum L β (fun _ _ => 1) := by
      refine contactIntegral_exterior_le hβ g ?_ e ?_
      · intro A B hB
        have htB : B.encard = ⊤ := Set.encard_eq_top_iff.mpr hB
        have h3 : 3 * j ≠ 0 := by omega
        by_cases hA : A.Finite <;>
          simp [g, finLift, hA, dampedScore, relativeVolume, htB,
            ENNReal.top_div_of_ne_top, h3]
      · intro A x
        simp only [g, finLift_coe]
        apply exterior_damped_integral hβ j hj A (x : Site) x.2 Dw
        intro R hR
        have h := hCw L β hb A x R hR
        simp only [Real.toNNReal_coe, siteScore] at h ⊢
        rw [show ((↑(4 * j : ℕ) : ℝ) / 2) = ↑(2 * j : ℕ) by push_cast; ring,
          Real.rpow_natCast, Real.rpow_natCast] at h
        refine h.trans (mul_le_mul_left ?_ _)
        have hcoef : 0 ≤ max Cw 0 * (5 : ℝ) ^ (2 * j) :=
          mul_nonneg (le_max_right _ _) (by positivity)
        rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul hcoef]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ max Cw 0 * (1 + ((β : ℝ) ^ 2)⁻¹) ^ (2 * j) * R ^ (2 * j) := by
            gcongr
            exact le_max_left _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb₅ _) (le_max_right _ _))
            (pow_nonneg hR.le _)
    exact (ENNReal.div_le_div_right (hbound.trans_eq (congrArg (e * ·) hmass)) N).trans_eq
      (ENNReal.mul_div_cancel_right hN0 hNt)

  have hsplit : P (fun A B => (mergeRate L A B / scoreScale L β) ^ j) ≤ C * S := by
    have hexp :
        Auxiliary415.pairNum L β (fun A B => (mergeRate L A B / scoreScale L β) ^ j) ≤
          Auxiliary415.pairNum L β (fun A B => q * (p B + (g A B + (1 + Z B ^ j)))) := by
      apply contactIntegral_mono hβ
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_shape_probability_pos hβ] with ω hfin hpos
      rintro ⟨B, ⟨x, rfl⟩, hne⟩
      let U := (hfin 0).toFinset
      let A := (hfin x).toFinset
      have hU : (U : Set Site) = cluster ω 0 := (hfin 0).coe_toFinset
      have hA : (A : Set Site) = cluster ω x := (hfin x).coe_toFinset
      have hxU : x ∉ U := fun h => hne (cluster_eq_of_mem (hU ▸ (show x ∈ (U : Set Site) from h)))
      have hxA : x ∈ (A : Set Site) := hA.symm ▸ mem_cluster_self ω x
      have hdis : Disjoint A (∅ ∪ U) := by
        rw [Finset.empty_union]
        exact Finset.disjoint_left.2 fun y hy =>
          Auxiliary45.cluster_disjoint_of_root_cluster_eq ω U hU.symm hxU
            (hA ▸ (show y ∈ (A : Set Site) from hy))
      have hprob := hpos x
      rw [← hA] at hprob
      have hdiff := (cluster_shape_score_difference hL₁ hb ∅ A U x hxA hdis
        (Finset.disjoint_empty_right U)).2
        (by simpa only [clusterOff_empty, Real.toNNReal_coe] using hprob)
      have hw : (mergeRate L A U).toReal = shapeScore L β U A - shapeScore L β ∅ A := by
        simpa only [Finset.empty_union, shapeScore_eq L β U hxA, shapeScore_eq L β ∅ hxA,
          siteScore] using hdiff.2.2
      change (mergeRate L (cluster ω 0) (cluster ω x) / scoreScale L β) ^ j ≤
        q * (p (cluster ω x) + (g (cluster ω 0) (cluster ω x) + (1 + Z (cluster ω x) ^ j)))
      rw [← hU, ← hA, Auxiliary45.mergeRate_symm L U A]
      have hW := score_difference_pow_le j (Auxiliary57.mergeRate_lt_top L A U).ne hw
      have hbase : (mergeRate L A U / scoreScale L β) ^ j ≤
          q * (p A + scaledScore L β U A ^ j) := by
        simpa only [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, p, scaledScore_pow, mul_assoc,
          add_mul, q] using mul_le_mul_left hW ((scoreScale L β ^ j)⁻¹)
      apply hbase.trans
      apply mul_le_mul_right
      apply add_le_add_right _ (p A)
      change scaledScore L β U A ^ j ≤ finLift (fun U => dampedScore j L β U A) (U : Set Site) +
        (1 + Z A ^ j)
      rw [finLift_coe]
      let v := max 1 (Z A)
      have hv : v ^ j ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne'
      have hvt : v ^ j ≠ ⊤ := ENNReal.pow_ne_top (max_lt_iff.mpr ⟨by simp, by
        change ((A : Set Site).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) < ⊤
        exact ENNReal.div_lt_top (by simp) (ENNReal.ofReal_pos.mpr hζ).ne'⟩).ne
      have hmax : v ^ j ≤ 1 + Z A ^ j := by
        rcases le_total (Z A) 1 with h | h
        · simpa only [v, max_eq_left h, one_pow] using (le_self_add : 1 ≤ 1 + Z A ^ j)
        · simpa only [v, max_eq_right h] using (le_add_self : Z A ^ j ≤ 1 + Z A ^ j)
      have hy := Auxiliary84.le_add_div_cube (scaledScore L β U A ^ j) (v ^ j) hv hvt
      simp only [← pow_mul, show j * 4 = 4 * j by omega, show j * 3 = 3 * j by omega] at hy
      exact hy.trans (by rw [add_comm]; exact add_le_add_right hmax _)
    refine (ENNReal.div_le_div_right hexp N).trans ?_
    change P (fun A B => q * (p B + (g A B + (1 + Z B ^ j)))) ≤ C * S
    rw [hPmul q ENNReal.ofReal_ne_top, hPadd, hPadd, hPadd, hPone]
    dsimp only [C]
    rw [mul_assoc]
    apply mul_le_mul_right
    calc
      _ ≤ c * S + (e + (1 + c * S)) := add_le_add hp (add_le_add hg (add_le_add le_rfl hvolume))
      _ ≤ _ := by
        simp only [add_mul, one_mul]
        exact add_le_add le_rfl (add_le_add (by simpa using mul_le_mul_right hS e)
          (add_le_add hS le_rfl))

  let H := ENNReal.ofReal (G * χ)
  have hB : 0 ≤ flowB L β := by unfold flowB; positivity
  have hscale : scoreScale L β / H = ENNReal.ofReal (flowB L β) := by
    dsimp only [scoreScale, H]
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hG hχ), flowB, flowV,
      Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le]
    congr 1
    change Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) =
      Real.sqrt (zetaReal L β) / chiReal L β / flowG L β
    field_simp
  have hmark (A B : Set Site) :
      Y A B ^ j = ENNReal.ofReal (flowB L β ^ j) *
        (mergeRate L A B / scoreScale L β) ^ j := by
    change (mergeRate L A B / H) ^ j = _
    rw [ENNReal.ofReal_pow hB, ← hscale, ← mul_pow]
    congr 1
    simp only [div_eq_mul_inv]
    symm
    calc
      _ = (scoreScale L β * (scoreScale L β)⁻¹) * (mergeRate L A B * H⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (scoreScale_ne_zero hβ) (scoreScale_ne_top _ _), one_mul]
  change P (fun A B => Y A B ^ j) ≤ _
  simp_rw [hmark]
  rw [hPmul _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hCtop]
  calc
    _ ≤ ENNReal.ofReal (flowB L β ^ j) * (C * S) := mul_le_mul_right hsplit _
    _ = _ := by dsimp only [S]; ac_rfl

private theorem attachRate_bound {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c : ℝ} (hc : 0 < c) (hG : c ≤ flowG L β)
    {m : ℕ} (hm : m = 1 ∨ m = 2) (A : Set (Fin 6 → ℤ)) :
    finLift (attachRate L β m) A ≤ c⁻¹ := by
  refine (Auxiliary1014.finLift_attachRate_le L β m (hc.trans_le hG) ?_ hm A).trans (inv_anti₀ hc hG)
  intro F _ hF _ h
  obtain ⟨h₁, _, h₂⟩ := first_second_attach_rate_bounds hL hβ F hF
  rcases h with rfl | rfl
  · exact h₁
  · exact h₂

private theorem volume_power {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) {C : ℝ}
    (h : (volumeMoment L β (n + 1)).toReal / (chiReal L β * zetaReal L β ^ n) ≤ C) :
    volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ n) ≤
      ENNReal.ofReal C := by
  rw [Auxiliary253.volumeBiased_Z_eq hβ n, Auxiliary2967.volumeBiased_normalizedVolume_pow hβ n]
  exact ENNReal.ofReal_le_ofReal h

private theorem order_exists {d : ℝ} (hd : 0 < d) (P : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ P ≤ d * n := by
  obtain ⟨k, hk⟩ := exists_nat_ge (P / d)
  refine ⟨k + 1, by omega, ?_⟩
  have hkd := (div_le_iff₀ hd).mp hk
  push_cast
  nlinarith

private theorem power_bound {j d : ℝ} (hj : 0 < j) {x : ℝ≥0∞}
    (hx : ENNReal.ofReal (j ^ (-d)) ≤ x) (n : ℕ) :
    1 ≤ ENNReal.ofReal (j ^ (d * n)) * x ^ n := by
  have hm : ENNReal.ofReal (j ^ d) * ENNReal.ofReal (j ^ (-d)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hj, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have h := mul_le_mul_right hx (ENNReal.ofReal (j ^ d))
  rw [hm] at h
  calc
    (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (j ^ d) * x) ^ n := one_le_pow₀ h
    _ = _ := by
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hj.le]

private theorem shell_threshold {j ε z c : ℝ} (hj : 0 < j) (hz : 0 < z)
    (hc : c⁻¹ ≤ j ^ (-ε))
    (h : 1 + j ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < c⁻¹) :
    j ^ (-2 * ε) < z := by
  by_contra! hsmall
  have hpow := Real.rpow_le_rpow_of_nonpos hz hsmall (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hj.le (-2 * ε))
  rw [← Real.rpow_mul hj.le, ← Real.rpow_add hj,
    show -2 * ε + (-2 * ε) * -(1 / 2 : ℝ) = -ε by ring] at hmul
  linarith

end AttachmentShellAndPairRowTailsOnHistoryV2Plain

open AttachmentShellAndPairRowTailsOnHistoryV2Plain

set_option linter.unusedVariables false in
theorem attachment_shell_and_pair_row_tails_on_history_v2
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ) :
    (∀ ε P : ℝ, 0 < ε → ε ≤ 1 / 10 → 0 < P →
      ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
          1 + b ≤ j ^ (-K₀) →
          let Site := Fin 6 → ℤ
          let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
          (∀ β : ℝ≥0, S β →
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let lam := flowLambda L β
            let ξ := corrLength L β
            let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
            let Ω := j ^ (-(1 / 1000000 : ℝ))
            let Ωplus := j ^ (-(1 / 128 : ℝ))
            let ψ := F22.psiAtFrequency L β
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
              volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
                markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
                ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
            let H (A D : Set Site) : ℝ≥0∞ :=
              (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
                if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
              (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
            let P (f : Set Site → Set Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                  (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let loss (m : ℕ) (A D : Set Site) :=
              finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
            c₀ ≤ G ∧ G ≤ C₀ ∧ flowB L β ≤ M ∧
            |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
            c₀ * j ≤ lam ∧
            lam ≤ C₀ * j ∧
            c₀ ≤ flowV L β ∧
            flowV L β ≤ C₀ ∧
            lossP L β < ⊤ ∧
            ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
            (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
            (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
              twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
            (∀ θ, w θ ≤ 2 * Ω →
              let Φ := volumeBiased L β (fun A =>
                ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
              let u := normalizedMark L β θ
              let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
              let err := F22.operatorProfileError L β θ
              Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
              |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
                |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
                |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
            (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
              (∀ i, w (k i) ≤ 2 * Ω) →
              let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
              Integrable (fun q => f q.1) (rootedLaw L β) ∧
              ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
            (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
            (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
            volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
              ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
            boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
            P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
            (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
              (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
              (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
              volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
                ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
            (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
              (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
                  (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
                (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
            (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
              let E (ω : Bond → Bool) (v : Site) :=
                let σ := closeAt U ω
                ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
                  ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                    p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                    m ≤ ({e ∈ pivotalBonds σ u v |
                      p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                        p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                    ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                      ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                        ℝ≥0∞) ≤ ENNReal.ofReal R
              (∫⁻ ω, ∑' v : clusterOff U ω u,
                  (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
                ENNReal.ofReal (128 * Real.exp 1 * Real.exp
                  (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
                  (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
            (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
              (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
                ∑' v : clusterOff U ω u,
                  ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                    pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
                ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
          (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
            ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
            ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
            volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
              ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
                volumeBiased L βy f ^ (1 - 1 / q)) →
          ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
          ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let D (m : ℕ) := finLift (attachRate L β m)
            ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, j ^ 2 ≤ z → z ≤ j⁻¹ →
              volumeBiased L β (fun A => if ENNReal.ofReal z < Z A ∧
                  Z A ≤ ENNReal.ofReal (2 * z) ∧
                  1 + j ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then 1 else 0) ≤
                ENNReal.ofReal (C * j ^ P)) ∧
    (∀ γ P : ℝ, 0 < γ → 0 < P →
      ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
          1 + b ≤ j ^ (-K₀) →
          let Site := Fin 6 → ℤ
          let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
          (∀ β : ℝ≥0, S β →
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let lam := flowLambda L β
            let ξ := corrLength L β
            let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
            let Ω := j ^ (-(1 / 1000000 : ℝ))
            let Ωplus := j ^ (-(1 / 128 : ℝ))
            let ψ := F22.psiAtFrequency L β
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
              volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
                markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
                ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
            let H (A D : Set Site) : ℝ≥0∞ :=
              (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
                if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
              (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
            let P (f : Set Site → Set Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                  (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let loss (m : ℕ) (A D : Set Site) :=
              finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
            c₀ ≤ G ∧ G ≤ C₀ ∧ flowB L β ≤ M ∧
            |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
            c₀ * j ≤ lam ∧
            lam ≤ C₀ * j ∧
            c₀ ≤ flowV L β ∧
            flowV L β ≤ C₀ ∧
            lossP L β < ⊤ ∧
            ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
            (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
            (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
              twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
            (∀ θ, w θ ≤ 2 * Ω →
              let Φ := volumeBiased L β (fun A =>
                ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
              let u := normalizedMark L β θ
              let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
              let err := F22.operatorProfileError L β θ
              Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
              |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
                |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
                |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
            (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
              (∀ i, w (k i) ≤ 2 * Ω) →
              let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
              Integrable (fun q => f q.1) (rootedLaw L β) ∧
              ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
            (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
            (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
            volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
              ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
            boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
            P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
            (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
              (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
              (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
              volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
                ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
            (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
              (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
                  (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
                (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
            (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
              let E (ω : Bond → Bool) (v : Site) :=
                let σ := closeAt U ω
                ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
                  ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                    p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                    m ≤ ({e ∈ pivotalBonds σ u v |
                      p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                        p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                    ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                      ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                        ℝ≥0∞) ≤ ENNReal.ofReal R
              (∫⁻ ω, ∑' v : clusterOff U ω u,
                  (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
                ENNReal.ofReal (128 * Real.exp 1 * Real.exp
                  (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
                  (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
            (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
              (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
                ∑' v : clusterOff U ω u,
                  ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                    pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
                ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
          (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
            ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
            ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
            volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
              ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
                volumeBiased L βy f ^ (1 - 1 / q)) →
          ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
          ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let D (m : ℕ) := finLift (attachRate L β m)
            let Dstar := fun A => 1 + D 1 A + D 2 A
            E (fun A C => if ENNReal.ofReal (j ^ (-γ)) < Y A C * ENNReal.ofReal (Dstar A)
                then 1 else 0) ≤ ENNReal.ofReal (C * j ^ P)) := by
  refine ⟨?_, ?_⟩
  · intro ε P hε _ _
    obtain ⟨n, hn, hnP⟩ := order_exists (show 0 < 2 * ε by positivity) P
    obtain ⟨u, hu, hu1, hsmall⟩ := Auxiliary1014.exists_small ε c₀⁻¹ hε
    let B := max 1 (Cmom (n + 1))
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨n + 1, by omega, 1, by norm_num, B, hB, u / 2,
      ⟨by positivity, by linarith⟩, ?_⟩
    intro L hL a b j _ hj hj₀ _ Site S hist _ _ _ _ β hβ _ Site' G χ ζ Z D m hm z hz _
    have hj1 : j ≤ 1 := by linarith
    have hcj := hsmall j hj (by linarith)
    obtain ⟨hG, _, _, _, _, _, _, hvol, _⟩ := hist β hβ
    have hz0 : 0 < z := lt_of_lt_of_le (sq_pos_of_pos hj) hz
    have hpow := volume_power hβ.1 n (C := B) (by
      simpa only [Nat.add_sub_cancel] using
        ((hvol (n + 1) (by omega) le_rfl).2.trans (le_max_right 1 (Cmom (n + 1)))))
    have hpoint (A : Set Site') :
        (if ENNReal.ofReal z < Z A ∧ Z A ≤ ENNReal.ofReal (2 * z) ∧
            1 + j ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (j ^ ((2 * ε) * n)) * Z A ^ n := by
      split_ifs with h
      · have hD := attachRate_bound hL hβ.1 hc₀ hG hm A
        have hlarge := shell_threshold hj hz0 hcj (h.2.2.trans_le hD)
        exact power_bound (d := 2 * ε) hj (by
          rw [show -(2 * ε) = -2 * ε by ring]
          exact (ENNReal.ofReal_le_ofReal hlarge.le).trans h.1.le) n
      · exact zero_le
    refine (Auxiliary530.vb_mono L β hpoint).trans ?_
    rw [volumeBiased_const_mul hβ.1]
    calc
      _ ≤ ENNReal.ofReal (j ^ ((2 * ε) * n)) * ENNReal.ofReal B := mul_le_mul' le_rfl hpow
      _ ≤ ENNReal.ofReal (B * j ^ P) := by
        rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 hnP) hB.le)
  · intro γ P hγ _
    obtain ⟨n, hn, hnP⟩ := order_exists hγ P
    obtain ⟨C₁, hC₁⟩ := rate_moment n hn
    let B := 1 + c₀⁻¹ + c₀⁻¹
    let V := max 1 (Cmom (2 * n + 1))
    let R := max 1 C₁ * max 1 M ^ n * (1 + C₀) * (1 + V)
    have hB : 0 < B := by dsimp [B]; positivity
    have hR : 0 < R := by
      have hC : 0 < max 1 C₁ := zero_lt_one.trans_le (le_max_left _ _)
      have hM : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
      have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
      dsimp [R]
      positivity
    refine ⟨2 * n + 1, by omega, 1, by norm_num, B ^ n * R, by positivity, 1 / 2,
      by norm_num, ?_⟩
    intro L hL a b j _ hj hj₀ _ Site S hist _ _ _ _ β hβ _ Site' G χ ζ E Y D Dstar
    have hj1 : j ≤ 1 := by linarith
    obtain ⟨hG, _, hscale, _, heta, hhalf, _, hvol, _⟩ := hist β hβ
    have hGpos := hc₀.trans_le hG
    have hscale0 : 0 ≤ flowB L β := by unfold flowB; positivity
    have heta' : eta1 L β ≤ ENNReal.ofReal C₀ := by
      calc
        eta1 L β ≤ eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) :=
          le_self_add.trans le_self_add
        _ ≤ ENNReal.ofReal (C₀ * j) := heta
        _ ≤ ENNReal.ofReal C₀ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC₀.le hj1)
    have hvol' := volume_power hβ.1 (2 * n) (C := V) (by
      simpa only [Nat.add_sub_cancel] using
        ((hvol (2 * n + 1) (by omega) le_rfl).2.trans (le_max_right 1 (Cmom (2 * n + 1)))))
    have hV : 0 ≤ V := zero_le_one.trans (le_max_left _ _)
    have hmoment : Auxiliary1014.pairE L β (fun A C => Y A C ^ n) ≤ ENNReal.ofReal R := by
      have hr := hC₁ L hL β hβ.1 hhalf
      dsimp only at hr
      simp only [Nat.add_sub_cancel] at hr
      refine hr.trans ?_
      have hcoeff : C₁ * flowB L β ^ n ≤ max 1 C₁ * max 1 M ^ n :=
        mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hscale0
          (hscale.trans (le_max_right _ _)) _) (pow_nonneg hscale0 _)
          (zero_le_one.trans (le_max_left _ _))
      have hroot (x : ℝ≥0∞) : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        simpa only [ENNReal.rpow_one] using
          ENNReal.rpow_le_rpow_of_exponent_le (show (1 : ℝ≥0∞) ≤ 1 + x by exact le_self_add)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
      calc
        _ ≤ ENNReal.ofReal (max 1 C₁ * max 1 M ^ n) *
            (1 + ENNReal.ofReal C₀) * (1 + ENNReal.ofReal V) :=
          mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff)
            ((hroot _).trans (add_le_add le_rfl heta')))
            ((hroot _).trans (add_le_add le_rfl hvol'))
        _ = _ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hC₀.le,
            ← ENNReal.ofReal_add zero_le_one hV, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
    have hD (A : Set Site') : Dstar A ≤ B := by
      exact add_le_add (add_le_add le_rfl (attachRate_bound hL hβ.1 hc₀ hG (Or.inl rfl) A))
        (attachRate_bound hL hβ.1 hc₀ hG (Or.inr rfl) A)
    change Auxiliary1014.pairE L β (fun A C =>
      if ENNReal.ofReal (j ^ (-γ)) < Y A C * ENNReal.ofReal (Dstar A) then 1 else 0) ≤ _
    refine (Auxiliary1014.pairE_mono L β (g := fun A C =>
      ENNReal.ofReal (B ^ n * j ^ (γ * n)) * Y A C ^ n) ?_).trans ?_
    · intro A C
      split_ifs with h
      · refine (power_bound hj h.le n).trans ?_
        rw [mul_pow]
        calc
          _ ≤ ENNReal.ofReal (j ^ (γ * n)) * (Y A C ^ n * ENNReal.ofReal B ^ n) := by
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
              (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hD A)) n))
          _ = _ := by
            rw [← ENNReal.ofReal_pow hB.le, ENNReal.ofReal_mul (by positivity)]
            ring
      · exact zero_le
    rw [Auxiliary1014.pairE_const_mul L β _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ENNReal.ofReal (B ^ n * j ^ (γ * n)) * ENNReal.ofReal R := mul_le_mul' le_rfl hmoment
      _ ≤ ENNReal.ofReal (B ^ n * R * j ^ P) := by
        rw [← ENNReal.ofReal_mul (show 0 ≤ B ^ n * j ^ (γ * (n : ℝ)) by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = B ^ n * R * j ^ (γ * n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 hnP)
            (by positivity)

end Z6
