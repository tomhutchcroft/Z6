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
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.TwoContactEndsPivotalBoundsAux2
import Z6.Proofs.MarkedContactShortStretchMomentAux
import Z6.Assembly.ShapeScoreUntruncated
import Z6.Assembly.ShapeScoreWeighted
import Z6.Assembly.MomentGenerator
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-!
# Pivotal moments in the removal measures on a general history

The contact score argument and both high-moment estimates apply at a single subcritical point.
Interpolate with the two masses controlled by the coarse loss bound on the given interval.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2991.NormalizedRemovalPivotalMomentsOnHistory

private theorem pair_rate (j : ℕ) (hj : 1 ≤ j) :
    ∃ C₁ : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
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
  obtain ⟨Cs, hCs⟩ := shape_score_untruncated (2 * j) (by omega)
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
  obtain ⟨_, hmean, hleft, hright, _⟩ := @moment_generator L hL₁ β hβ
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
      have hdiff := (@cluster_shape_score_difference L hL₁ β hb ∅ A U x hxA hdis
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

private theorem interaction_sum_le_one {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) (c : Site) :
    (∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (interaction L ((i : Site) - c))) ≤ 1 := by
  calc
    _ ≤ ∑' i : Site, ENNReal.ofReal (interaction L (i - c)) :=
      CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable
    _ = 1 := by
      trans ∑' i : Site, ENNReal.ofReal (interaction L i)
      · exact (Equiv.subRight c).tsum_eq (fun i => ENNReal.ofReal (interaction L i))
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L),
        Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

private theorem deficit_weight_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (c : Site) :
    (∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
      ENNReal.ofReal (interaction L i * interaction L ((j : Site) - c) *
        offDeficit L β A 1 1 i j)) ≤ ENNReal.ofReal (chiReal L β ^ 2) := by
  have hkernel (i j : Site) : offDeficit L β A 1 1 i j ≤ chiReal L β ^ 2 := by
    simpa only [volumeMoment_one, chiReal_coe, pow_two] using
      Auxiliary271.offDeficit_le hβ A 1 1 le_rfl le_rfl i j
  calc
    _ ≤ ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
        ENNReal.ofReal (interaction L i) * ENNReal.ofReal (interaction L ((j : Site) - c)) *
          ENNReal.ofReal (chiReal L β ^ 2) := by
      refine tsum_le_tsum fun i => tsum_le_tsum fun j => ?_
      rw [← ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
        ← ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
          (Bridge.interaction_nonneg L _))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hkernel i j)
        (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)))
    _ = (∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (interaction L i)) *
        ((∑' j : {j : Site // j ∉ A}, ENNReal.ofReal (interaction L ((j : Site) - c))) *
          ENNReal.ofReal (chiReal L β ^ 2)) := by
      simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := by
      have hzero := interaction_sum_le_one hL A 0
      simp only [sub_zero] at hzero
      calc
        _ ≤ 1 * (1 * ENNReal.ofReal (chiReal L β ^ 2)) :=
          mul_le_mul' hzero (mul_le_mul_left (interaction_sum_le_one hL A c) _)
        _ = _ := by simp

private theorem removal_integral_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Config → Site → ℝ≥0∞) :
    (∫⁻ ω, finLift (fun A : Finset Site =>
      ∑ c ∈ A, F ω c *
        ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
          ENNReal.ofReal (interaction L i * interaction L ((j : Site) - c) *
            offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (chiReal L β ^ 2) *
        (∫⁻ ω, ∑' c : cluster ω 0, F ω c ∂percolationMeasure L β) := by
  classical
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hω (by rw [h]; rfl)
  have hsum : (∑' c : (hfin.toFinset : Set Site), F ω c) = ∑ c ∈ hfin.toFinset, F ω c :=
    Finset.tsum_subtype hfin.toFinset (F ω)
  rw [← hfin.coe_toFinset, finLift_coe, hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ =>
    (mul_le_mul_right (deficit_weight_le hL hβ hfin.toFinset c) (F ω c)).trans_eq
      (mul_comm _ _)

-- One clock conversion serves both the empty and the exterior deletion set.
private theorem scaled_pivotal {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hhalf : 1 / 2 ≤ (β : ℝ))
    (hG : 0 < flowG L β) {M : ℝ} (hM : flowB L β ≤ M)
    (k : ℕ) (D : ℝ) (V : ℝ≥0∞) (U : Finset Site) (u : Site)
    (hp : (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
          (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ k)
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (D * zetaReal L β ^ ((k : ℝ) / 2)) * susceptibility L β * V) :
    let n := flowG L β * chiReal L β / switchingFactor L β
    (∫⁻ ω, ∑' v : clusterOff U ω u,
        ENNReal.ofReal ((pivotalDist (closeAt U ω) u v : ℝ) / n) ^ k
      ∂percolationMeasure L β) ≤
      susceptibility L β * (ENNReal.ofReal (|D| * (2 * M) ^ k) * V) := by
  intro n
  have hb : 0 < (β : ℝ) := by linarith
  have hs : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hs
  have hz : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hs)
  let s := ((β : ℝ) * (flowG L β * chiReal L β))⁻¹
  have hs₀ : 0 ≤ s := by unfold s; positivity
  have hB : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hscale : s * Real.sqrt (zetaReal L β) ≤ 2 * M := by
    have he : s * Real.sqrt (zetaReal L β) = flowB L β / (β : ℝ) := by
      rw [flowB, flowV, Real.sqrt_div hz, Real.sqrt_sq hχ.le]
      unfold s
      field_simp
    rw [he, div_le_iff₀ hb]
    nlinarith only [hM, mul_nonneg (hB.trans hM) (sub_nonneg.mpr hhalf)]
  have hcoef : s ^ k * (D * zetaReal L β ^ ((k : ℝ) / 2)) ≤ |D| * (2 * M) ^ k := by
    rw [show (k : ℝ) / 2 = 1 / 2 * k by ring, Real.rpow_mul hz, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, mul_left_comm, ← mul_pow]
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) hscale _)
      (by positivity) (abs_nonneg D)
  have he (d : ℕ) : ENNReal.ofReal ((d : ℝ) / n) ^ k =
      ENNReal.ofReal (s ^ k) * ENNReal.ofReal (((β : ℝ) * switchingFactor L β * d) ^ k) := by
    have heq : (d : ℝ) / n = s * ((β : ℝ) * switchingFactor L β * d) := by
      dsimp only [s, n]
      rw [div_div_eq_mul_div]
      field_simp
    rw [heq, ENNReal.ofReal_mul hs₀, mul_pow, ENNReal.ofReal_pow hs₀,
      ENNReal.ofReal_pow (show 0 ≤ (β : ℝ) * switchingFactor L β * d from by
        unfold switchingFactor
        exact mul_nonneg (mul_nonneg hb.le (div_nonneg (by unfold entryJ; positivity)
          (sub_nonneg.mpr (Real.one_le_exp (by unfold entryJ; positivity))))) (Nat.cast_nonneg _))]
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hp _).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs₀ _)]
  exact (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _) _).trans_eq
    (by ac_rfl)

/-- Uniform high moments for the two removal measures, from the pointwise estimates in the history
hypotheses. The contact measure uses the pivotal order twice as high and the pair rate of order
two. -/
theorem high (r : ℕ) (hr : 1 ≤ r) (c₀ C₀ M : ℝ) (hc₀ : 0 < c₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
      c₀ ≤ flowG L β → flowB L β ≤ M → eta1 L β ≤ ENNReal.ofReal C₀ →
        let Site := Fin 6 → ℤ
        let J := 2 * r + 5
        let χ := chiReal L β
        let ζ := zetaReal L β
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) →
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) →
        let G := flowG L β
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
        let normalizer := ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let H (q : ℝ) :=
          (∫⁻ ω, finLift (fun A : Finset (Fin 6 → ℤ) =>
            ∑ c ∈ A, ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / nχ) ^ q *
              ∑' (i : {i : Fin 6 → ℤ // i ∉ A}) (j : {j : Fin 6 → ℤ // j ∉ A}),
                ENNReal.ofReal (interaction L i * interaction L ((j : Fin 6 → ℤ) - c) *
                  offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) / normalizer
        let C (q : ℝ) :=
          ν 1 (fun ω _ u _ => ENNReal.ofReal ((pivotalDist ω (u 0) (u 1) : ℝ) / nχ) ^ q)
        H r ≤ R ∧ C r ≤ R := by
  obtain ⟨A, hA⟩ := pair_rate 2 (by decide)
  let V (k : ℕ) := (1 + ENNReal.ofReal (Cmom k)) ^ (1 / 2 : ℝ)
  let E (k : ℕ) := ENNReal.ofReal (|Cpiv k| * (2 * M) ^ k) * V (k + 2)
  let P := ENNReal.ofReal (|A| * M ^ 2) * (1 + ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) * V 5
  let D := ENNReal.ofReal (c₀ ^ (-(1 / 2) : ℝ)) * P ^ (1 / 2 : ℝ) *
    E (2 * r) ^ (1 / 2 : ℝ)
  refine ⟨E r / ENNReal.ofReal (c₀ ^ 2) + ENNReal.ofReal (2 ^ r) * (D + D), ?_, ?_⟩
  · have htE (k : ℕ) : E k ≠ ⊤ := by unfold E V; finiteness
    have htP : P ≠ ⊤ := by unfold P V; finiteness
    have htD : D ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) htP))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (htE _))
    exact ENNReal.add_ne_top.mpr ⟨(ENNReal.div_lt_top (htE _)
      (ENNReal.ofReal_pos.mpr (pow_pos hc₀ 2)).ne').ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨htD, htD⟩)⟩
  intro L hL β hβ hhalf hGc hM hη X J χ ζ Z hvol hpiv G ν a nχ normalizer H C
  have hG : 0 < G := hc₀.trans_le hGc
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hb : 0 < (β : ℝ) := by linarith
  have ha : 0 < a := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb (entryJ_pos hL))))
  have hn : 0 < nχ := div_pos (mul_pos hG hχ) ha
  have hV (m : ℕ) (hm : m + 1 ≤ J) :
      (1 + volumeBiased L β (fun A => Z A ^ m)) ^ (1 / 2 : ℝ) ≤ V (m + 1) := by
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply add_le_add_right
    dsimp only [Z, ζ]
    rw [Auxiliary253.volumeBiased_Z_eq hβ, Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_sub_cancel] using
      (hvol (m + 1) (by omega) hm).2)
  have hE (k : ℕ) (hk : 1 ≤ k) (hk' : k + 2 ≤ J) (U : Finset X) (u : X) :
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal ((pivotalDist (closeAt U ω) u v : ℝ) / nχ) ^ k
        ∂percolationMeasure L β) ≤ susceptibility L β * E k := by
    refine (scaled_pivotal hβ hhalf hG hM k (Cpiv k) _ U u
      (hpiv k hk (by omega) U u)).trans ?_
    exact mul_le_mul_right (mul_le_mul_right (hV (k + 1) hk') _) _
  constructor
  · refine le_trans ?_ le_self_add
    have hroot : (∫⁻ ω, ∑' v : cluster ω 0,
        ENNReal.ofReal ((pivotalDist ω 0 v : ℝ) / nχ) ^ r ∂percolationMeasure L β) ≤
        susceptibility L β * E r := by
      refine le_trans (le_of_eq ?_) (hE r hr (by unfold J; omega) ∅ 0)
      refine lintegral_congr fun ω => ?_
      rw [Auxiliary271.closeAt_empty]
      exact congrArg (fun S : Set X =>
        ∑' v : S, ENNReal.ofReal ((pivotalDist ω 0 v : ℝ) / nχ) ^ r)
        (clusterOff_empty ω 0).symm
    simp only [H, ENNReal.rpow_natCast]
    refine (ENNReal.div_le_div_right (removal_integral_le hL hβ _) _).trans ?_
    refine (ENNReal.div_le_div_right (mul_le_mul_right hroot _) _).trans ?_
    have he : susceptibility L β = ENNReal.ofReal χ := by
      rw [show χ = (susceptibility L β).toReal from chiReal_coe L β,
        ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    have hd : normalizer = ENNReal.ofReal (G ^ 2) * ENNReal.ofReal (χ ^ 3) :=
      ENNReal.ofReal_mul (sq_nonneg _)
    change ENNReal.ofReal (χ ^ 2) * (susceptibility L β * E r) / normalizer ≤ _
    rw [he, hd, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← pow_succ,
      mul_comm (ENNReal.ofReal (χ ^ 3)), ENNReal.mul_div_mul_right _ _
        (ENNReal.ofReal_pos.mpr (pow_pos hχ 3)).ne' ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hc₀.le hGc 2))) _
  · refine le_trans ?_ le_add_self
    let F (ω : Bond → Bool) (u v : X) := ENNReal.ofReal (((pivotalDist ω u v : ℝ) / nχ) ^ r)
    have hF (u v : X) : Measurable (fun ω => F ω u v) :=
      (measurable_from_nat (f := fun k => ENNReal.ofReal (((k : ℝ) / nχ) ^ r))).comp
        (Auxiliary107.pivotalDist_measurable u v)
    have hsq (U : Finset X) (u : X) :
        (∫⁻ ω, ∑' v : clusterOff U ω u, F (closeAt U ω) u v ^ 2
          ∂percolationMeasure L β) ≤ susceptibility L β * E (2 * r) := by
      have he (d : ℕ) : ENNReal.ofReal (((d : ℝ) / nχ) ^ r) ^ 2 =
          ENNReal.ofReal ((d : ℝ) / nχ) ^ (2 * r) := by
        rw [ENNReal.ofReal_pow (by positivity), pow_mul']
      simp only [F, he]
      exact hE _ (by omega) (by unfold J; omega) U u
    have hB : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG.le
    have hcoef : A * flowB L β ^ 2 ≤ |A| * M ^ 2 :=
      mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hB hM _) (sq_nonneg _) (abs_nonneg _)
    have hpair := (hA L hL β hβ hhalf).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef)
        (ENNReal.rpow_le_rpow (add_le_add_right hη 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)))
        (hV 4 (by unfold J; omega)))
    have hmark (i : Fin (1 + 1)) : Auxiliary89.marked L β 1 (Auxiliary89.markPower nχ r i) ≤ D := by
      refine (Auxiliary88.marked_contact_cs hL hβ 1 i F hF _ hsq).trans ?_
      exact mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hc₀ hGc (by norm_num : -(1 / 2 : ℝ) ≤ 0)))
        (ENNReal.rpow_le_rpow hpair (by norm_num : (0 : ℝ) ≤ 1 / 2))) _
    have he (d : ℕ) : ENNReal.ofReal ((d : ℝ) / nχ) ^ r =
        ENNReal.ofReal (((d : ℝ) / nχ) ^ r) := (ENNReal.ofReal_pow (by positivity) _).symm
    simp only [C, ν, ENNReal.rpow_natCast, he]
    exact (Auxiliary89.marked_two_end_power hβ hn.le r (j := 1) 0 1).trans
      (mul_le_mul_right (add_le_add (hmark 0) (hmark 1)) _)

end Auxiliary2991.NormalizedRemovalPivotalMomentsOnHistory
end Z6
