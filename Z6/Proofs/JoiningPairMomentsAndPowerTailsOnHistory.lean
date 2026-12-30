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
import Z6.Assembly.ShapeScoreWeighted
import Z6.Assembly.ExplorationScores
import Z6.Assembly.MomentGenerator
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsOnHistoryAux
import Z6.Proofs.NormalizedAttachmentPairRowTailAux
import Z6.Proofs.PivotalPairAllPowerTail
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import all Z6.Proofs.JoiningPairRateMoment
import all Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Evolution.DeficitPositivity

/-!
# Joining pair moments and power tails on a history

Pointwise moment bounds supply a common higher moment of the sum of the marks. The tail estimate
uses only their marginals and a positive lower bound on the flow.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private theorem aux36_integer_rate_moment (j : ℕ) (hj : 1 ≤ j) :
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

open Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory
  (MomentBounds volume_biased_bound pair_volume pivotal_clock)

private theorem aux36_rpow_half_le (x : ℝ≥0∞) : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
  simpa only [ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow_of_exponent_le (show (1 : ℝ≥0∞) ≤ 1 + x from le_self_add)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)

private theorem aux36_pointwise_moments (q : ℝ) (hq : 0 ≤ q) (m : ℕ) (hm : 1 ≤ m)
    (hqm : q ≤ (m : ℝ)) (c₀ C₀ M : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ D > (0 : ℝ), ∀ {L J : ℕ} {β : ℝ≥0}, 1 ≤ L → 2 * m + 2 ≤ J →
      (β : ℝ≥0∞) < criticalIntensity L → c₀ ≤ flowG L β → flowB L β ≤ M →
      1 / 2 ≤ (β : ℝ) → eta1 L β ≤ ENNReal.ofReal C₀ →
      MomentBounds L β J Cmom Cpiv →
      Auxiliary1014.pairE L β (fun A B => Auxiliary367.Z (zetaReal L β) A ^ q +
        Auxiliary367.Z (zetaReal L β) B ^ q) ≤ ENNReal.ofReal D ∧
      Auxiliary1014.pairE L β (fun A B => Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ q) ≤
        ENNReal.ofReal D ∧
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) *
            ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
              ENNReal.ofReal (interaction L (x.1 - u.1)) *
                ∑' v : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal ((pivotalDist ω x v : ℝ) / clockScale L β) ^ q) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal (D / flowG L β) := by
  obtain ⟨C, hC⟩ := aux36_integer_rate_moment m hm
  let V := 2 * c₀⁻¹ * |Cmom (m + 1)|
  let R := max 1 C * max 1 M ^ m * (1 + C₀) * (1 + |Cmom (2 * m + 1)|)
  let N := abs (|Cpiv m| * (2 * |M|) ^ m * (1 + Cmom (m + 2)) ^ (1 / 2 : ℝ))
  have hV : 0 ≤ V := by unfold V; positivity
  have hR : 0 ≤ R := by
    have hC₁ : 0 ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
    have hM₁ : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
    unfold R
    positivity
  have hN : 0 ≤ N := abs_nonneg _
  let D := 2 + V + R + N
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro L J β hL hJ hβ hGc hM hhalf heta hmoment
  have hG := hc₀.trans_le hGc
  have hmass : Auxiliary1014.pairE L β (fun _ _ => 1) ≤ 1 := Auxiliary2963.pair_one_le hL hβ
  have hadd (f g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
      Auxiliary1014.pairE L β (fun A B => f A B + g A B) =
        Auxiliary1014.pairE L β f + Auxiliary1014.pairE L β g :=
    Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory.pair_add hβ f g
  have hv := pair_volume hL hβ hc₀ hGc hmoment m (by omega)
  have hz : (2 * c₀⁻¹ * Cmom (m + 1) : ℝ) ≤ V :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · refine (Auxiliary1014.pairE_mono L β (g := fun A B => (1 + 1) +
      (Auxiliary367.Z (zetaReal L β) A ^ m + Auxiliary367.Z (zetaReal L β) B ^ m)) (fun A B => ?_)).trans ?_
    · rw [add_add_add_comm (1 : ℝ≥0∞) 1]
      exact add_le_add (Auxiliary2963.rpow_le_one_add_pow _ q hq m hqm)
        (Auxiliary2963.rpow_le_one_add_pow _ q hq m hqm)
    · rw [hadd, hadd]
      calc
        _ ≤ 1 + 1 + ENNReal.ofReal V :=
          add_le_add (add_le_add hmass hmass) (hv.trans (ENNReal.ofReal_le_ofReal hz))
        _ = ENNReal.ofReal (2 + V) := by rw [ENNReal.ofReal_add (by norm_num) hV]; norm_num
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [D]; linarith)
  · let Y := Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β))
    have hB : 0 ≤ flowB L β := by unfold flowB; positivity
    have hcoef : C * flowB L β ^ m ≤ max 1 C * max 1 M ^ m :=
      mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hB (hM.trans (le_max_right _ _)) _)
        (pow_nonneg hB _) (le_trans zero_le_one (le_max_left _ _))
    have hz' := volume_biased_bound hβ hmoment (2 * m) (by omega)
    have hy : Auxiliary1014.pairE L β (fun A B => Y A B ^ m) ≤ ENNReal.ofReal R := by
      have h := hC L hL β hβ hhalf
      simp only [Nat.add_sub_cancel] at h
      refine h.trans ?_
      calc
        _ ≤ ENNReal.ofReal (max 1 C * max 1 M ^ m) *
            (1 + ENNReal.ofReal C₀) * (1 + ENNReal.ofReal |Cmom (2 * m + 1)|) :=
          mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef)
            ((aux36_rpow_half_le _).trans (add_le_add le_rfl heta)))
            ((aux36_rpow_half_le _).trans
              (add_le_add le_rfl (hz'.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))))
        _ = _ := by
          have hC₁ : 0 ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
          have hM₁ : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hC₀.le,
            ← ENNReal.ofReal_add zero_le_one (abs_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    change Auxiliary1014.pairE L β (fun A B => Y A B ^ q) ≤ _
    refine (Auxiliary1014.pairE_mono L β (fun A B => Auxiliary2963.rpow_le_one_add_pow (Y A B) q hq m hqm)).trans ?_
    rw [hadd]
    exact (add_le_add hmass hy).trans (by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hR]
      exact ENNReal.ofReal_le_ofReal (by dsimp [D]; linarith))
  · let n := clockScale L β
    rw [Auxiliary1197.single_eq_marked hβ (clockScale L β) (fun x => x ^ q)]
    have hx (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (_ : x ∉ A) :
        (∫⁻ ω, ∑' v : clusterOff A ω x,
          ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / n) ^ q
          ∂percolationMeasure L β) ≤ susceptibility L β * ENNReal.ofReal (1 + N) := by
      have hS := Auxiliary47.offMoment_one_le_susceptibility L β A x
      have hNb : 1 ≤ ENNReal.ofReal (1 + N) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rcases hq.eq_or_lt with hzero | hpos
      · simp only [← hzero, ENNReal.rpow_zero, ENNReal.tsum_set_const, mul_one]
        simpa only [offMoment, pow_one] using
          hS.trans (by simpa only [mul_one] using mul_le_mul_right hNb (susceptibility L β))
      · refine (Auxiliary1005.red2 L β A x n q hpos hqm).trans ?_
        have hp := pivotal_clock hβ hhalf hG hM hmoment m hm (by omega) A x
        rw [ENNReal.ofReal_add zero_le_one hN, ENNReal.ofReal_one, mul_add, mul_one]
        exact add_le_add hS (hp.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_abs_self _)) _))
    have hk := Auxiliary1005.key L hL β hβ n q (1 + N) hx
    refine (ENNReal.div_le_div_right hk _).trans ?_
    have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
      rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    calc
      _ = ENNReal.ofReal ((1 + N) / flowG L β) := by
        rw [hχe, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul hχ.le,
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by dsimp [D]; linarith) hG.le)

set_option linter.unusedVariables false in
/-- The joint law keeps the three pair variables and any fixed number of normalized pivotal distances
with the displayed marginals. Zero insertion powers recover the unweighted tail. -/
theorem joining_pair_moments_and_power_tails_on_history_of_inputs
    (h_joining_pair_volume_moment : ∀ (q : ℝ) (hq : 0 ≤ q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal C)
    (h_joining_pair_rate_moment : ∀ (q : ℝ) (hq : 0 ≤ q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal C)
    (h_selecting_contact_pivotal_volume_tail : ∀ (q : ℝ) (hq : 0 < q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
              let nχ := G * χ / a
              let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
                rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
                  (A'.card : ℝ≥0∞) * ∫⁻ ω,
                    ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                      ENNReal.ofReal (attachWeight L A' x) *
                        ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                    ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
              marked (fun ω _ _ x v => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ) ^ q) ≤
                ENNReal.ofReal (C * G⁻¹))
    (h_pivotal_pair_all_power_tail : ∀ (n : ℕ) (q P ν aY aG : ℝ) (hq : 0 < q) (hP : 0 < P) (hν : 0 < ν)
    (haY : 0 ≤ aY) (haG : 0 ≤ aG) (hInsert : aY = 0 ∨ aG = 0)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let ζ := zetaReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
              let nχ := G * χ / a
              let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
                rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
                  (A'.card : ℝ≥0∞) * ∫⁻ ω,
                    ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                      ENNReal.ofReal (attachWeight L A' x) *
                        ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                    ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
              let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
              ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
                (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
                  (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
                (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
                  (∫⁻ p, f (p.2 k) ∂μ) =
                    marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
                (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                        if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                          Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                        else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P))
    (q : ℝ) (hq : 0 ≤ q)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        c₀ ≤ G ∧ flowB L β ≤ M ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ))) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let G := flowG L β
        let χ := chiReal L β
        let d := j
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)) := by
  -- Fix the moment constant before choosing the higher order for the tail.
  let m : ℕ := max 1 ⌈q⌉₊
  have hm : 1 ≤ m := le_max_left _ _
  have hqm : q ≤ (m : ℝ) := (Nat.le_ceil q).trans (by exact_mod_cast le_max_right 1 ⌈q⌉₊)
  obtain ⟨Cq, hCq, hfixed⟩ := aux36_pointwise_moments q hq m hm hqm c₀ C₀ M hc₀ hC₀ Cmom Cpiv
  refine ⟨Cq, hCq, ?_⟩
  intro P ν r s hP hν hr hs k
  let u := P / ν
  have hu : 0 ≤ u := div_nonneg hP.le hν.le
  let n : ℕ := max m ⌈q + r + u⌉₊
  have hmn : m ≤ n := le_max_left _ _
  have hn : 1 ≤ n := hm.trans hmn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqu : q + r + u ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right m ⌈q + r + u⌉₊)
  obtain ⟨D, hD, hhigher⟩ := aux36_pointwise_moments (n : ℝ) (by positivity) n hn le_rfl
    c₀ C₀ M hc₀ hC₀ Cmom Cpiv
  let E := ((k + 4 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (1 + D + D + D + k * (D / c₀))
  let C := 1 + c₀⁻¹ ^ s * E
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨2 * n + 2, by omega, 1, one_pos, C, by unfold C; positivity, 1 / 2, by norm_num, ?_⟩
  -- The coarse history supplies the estimates at this intensity directly.
  intro L hL a b j _ hj hj₀ _ Site S hist β hβ _ G χ d pair Y Z α nχ single
  obtain ⟨hGc, hM, heta, hhalf, _, hvol, hpiv⟩ := hist β hβ
  have hG : 0 < G := hc₀.trans_le hGc
  have hj₁ : j ≤ 1 := by linarith
  have heta' : eta1 L β ≤ ENNReal.ofReal C₀ :=
    (le_self_add.trans le_self_add).trans (heta.trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC₀.le hj₁)))
  have hmom : MomentBounds L β (2 * n + 2) Cmom Cpiv :=
    ⟨fun i hi hJ => (hvol i hi hJ).2, hpiv⟩
  obtain ⟨hz, hy, hp⟩ := hfixed hL (by omega) hβ.1 hGc hM hhalf heta' hmom
  refine ⟨hz, hy, hp, ?_⟩
  intro _ μ hpair hsingle
  obtain ⟨hz', hy', hp'⟩ := hhigher hL le_rfl hβ.1 hGc hM hhalf heta' hmom
  let μ' := μ.map Auxiliary1197.regroup
  have hm₀ : (∫⁻ _, (1 : ℝ≥0∞) ∂μ') ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact ((Auxiliary1197.group_pair μ (f := fun _ => 1) measurable_const).trans
      (hpair (fun _ _ _ => 1) measurable_const)).le.trans (Auxiliary2963.pair_one_le hL hβ.1)
  have hm₁ : (∫⁻ p, p.1.1 ^ (n : ℝ) ∂μ') ≤ ENNReal.ofReal D := by
    refine ((Auxiliary1197.group_pair μ (f := fun t => t.1 ^ (n : ℝ)) (by fun_prop)).trans
      (hpair (fun x _ _ => x ^ (n : ℝ)) (by fun_prop))).le.trans ?_
    exact (Auxiliary1014.pairE_mono L β (fun _ _ => le_self_add)).trans hz'
  have hm₁' : (∫⁻ p, p.1.2.1 ^ (n : ℝ) ∂μ') ≤ ENNReal.ofReal D := by
    refine ((Auxiliary1197.group_pair μ (f := fun t => t.2.1 ^ (n : ℝ)) (by fun_prop)).trans
      (hpair (fun _ y _ => y ^ (n : ℝ)) (by fun_prop))).le.trans ?_
    exact (Auxiliary1014.pairE_mono L β (fun _ _ => le_add_self)).trans hz'
  have hm₂ : (∫⁻ p, p.1.2.2 ^ (n : ℝ) ∂μ') ≤ ENNReal.ofReal D :=
    ((Auxiliary1197.group_pair μ (f := fun t => t.2.2 ^ (n : ℝ)) (by fun_prop)).trans
      (hpair (fun _ _ y => y ^ (n : ℝ)) (by fun_prop))).le.trans hy'
  have hm₃ (i : Fin k) : (∫⁻ p, (p.2 i) ^ (n : ℝ) ∂μ') ≤ ENNReal.ofReal (D / c₀) :=
    ((Auxiliary1197.group_single μ i (f := fun x => x ^ (n : ℝ)) (by fun_prop)).trans
      (hsingle i (fun x => x ^ (n : ℝ)) (by fun_prop))).le.trans
      (hp'.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hD.le hc₀ hGc)))
  -- The additional power P / ν gives j ^ P on the truncated set.
  have ht := Auxiliary1006.tail_bound k μ' j ν (q + r) 0 u n G s hj (add_nonneg hq hr)
    le_rfl hu (by simpa only [add_zero] using hqu) hn' _ _ _ _ hm₀ hm₁ hm₁' hm₂ hm₃
  have hpow : ν * u = P := by dsimp [u]; field_simp
  rw [hpow] at ht
  refine (Auxiliary1197.tail_transport μ G q r s hG.le hq hr (ENNReal.ofReal (d ^ (-ν)))).trans
    (ht.trans ?_)
  have hGi : G⁻¹ ^ s ≤ c₀⁻¹ ^ s :=
    Real.rpow_le_rpow (inv_nonneg.mpr hG.le) (inv_anti₀ hc₀ hGc) hs
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hGi)) le_rfl).trans ?_
  rw [Auxiliary1006.assemble _ _ _ _ _ _ _ _ (by positivity) (by positivity) hn' zero_le_one
    hD.le hD.le (by positivity)]
  change ENNReal.ofReal (j ^ P * c₀⁻¹ ^ s * E) ≤ ENNReal.ofReal (C * j ^ P)
  rw [show j ^ P * c₀⁻¹ ^ s * E = (c₀⁻¹ ^ s * E) * j ^ P by ring]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg hj.le _))

end Z6
