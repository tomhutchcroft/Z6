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
public import Z6.Combinatorics.PivotalOrder

public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.PairNormalizedContactMoment
import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Assembly.ShapeScoreWeighted
import Z6.Assembly.ExplorationScores
import Z6.Assembly.MomentGenerator
import Z6.Proofs.HigherTripleContactPairMoment
import all Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Evolution.DeficitPositivity
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.CycleGeneratorChordBound
import Z6.Proofs.TwoSeededCycleSwitching
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ResolvedTwoContactMassAndMarginal

/-! # Contact moments and chords on the coarse history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2654
noncomputable section

-- The lower intensity bound is available directly on the history. The constants are independent of
-- it.
theorem rate_moment (j : ℕ) (hj : 1 ≤ j) :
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

variable {L : ℕ} {β : ℝ≥0}

private theorem vol_le (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) {C : ℝ}
    (hm : (volumeMoment L β (n+1)).toReal /
      (chiReal L β * zetaReal L β ^ n) ≤ C) :
    volumeBiased L β (fun A => Auxiliary367.Z (zetaReal L β) A ^ n) ≤ ENNReal.ofReal C := by
  unfold Auxiliary367.Z Auxiliary367.size
  rw [Auxiliary253.volumeBiased_Z_eq hb n, volumeBiased_normalizedVolume_pow hb n]
  exact ENNReal.ofReal_le_ofReal hm

-- Moment of one selecting contact.
theorem single_moment {m : ℕ} (hm1 : 1 ≤ m) {M C1 Cp : ℝ} (hC1 : 0 < C1)
    (hLpos : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβhalf : 1/2 ≤ (β : ℝ)) (hB : flowB L β ≤ M)
    (hm : (volumeMoment L β (m+2)).toReal /
      (chiReal L β * zetaReal L β ^ (m+1)) ≤ C1)
    (hCp : ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
          (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ m)
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
        (1 + volumeBiased L β (fun A => Auxiliary367.Z (zetaReal L β) A ^ (m + 1))) ^ (1 / 2 : ℝ)) :
    Auxiliary367.singlePow L β m ≤ ENNReal.ofReal
      ((1 + (2 * |M|) ^ m * |Cp| * (1 + C1) ^ (1 / 2 : ℝ)) / flowG L β) := by
  let q := (m : ℝ)
  have hqm : q ≤ m := le_rfl
  have hq : 0 < q := by unfold q; exact_mod_cast (show 0 < m from hm1)
  set Cx : ℝ := 1 + (2 * |M|) ^ m * |Cp| * (1 + C1) ^ (1 / 2 : ℝ) with hCx
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχpos := chiReal_pos hβR
  have hζpos := zero_lt_one.trans_le (one_le_zetaReal hβR)
  have hβpos : 0 < (β : ℝ) := by linarith
  have hGpos := Auxiliary243.flowG_pos hLpos hβ
  have hB' : Real.sqrt (zetaReal L β / chiReal L β ^ 2) / flowG L β ≤ M := hB
  have hz := vol_le hβ (m+1) hm
  have hz2 : (1 + volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
      ENNReal.ofReal (zetaReal L β)) ^ (m + 1))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((1 + C1) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc _ ≤ 1 + ENNReal.ofReal C1 := add_le_add_right hz _
      _ = ENNReal.ofReal (1 + C1) := by
        rw [ENNReal.ofReal_add (by norm_num) hC1.le, ENNReal.ofReal_one]
  have hJ : 0 < entryJ L := by
    unfold entryJ
    have : 0 < rangeCount L := by
      unfold rangeCount
      have h3 : 3 ^ 6 ≤ (2 * L + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    exact inv_pos.2 (by exact_mod_cast this)
  have hapos : 0 < entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := by
    refine div_pos hJ ?_
    have := Real.add_one_lt_exp (mul_pos hβpos hJ).ne'
    linarith [mul_pos hβpos hJ]
  set a : ℝ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) with ha_def
  have hnχ : 0 < flowG L β * chiReal L β / a := by positivity
  have hDeq : (β : ℝ) * a * (flowG L β * chiReal L β / a) =
      (β : ℝ) * flowG L β * chiReal L β := by
    field_simp
  have hDpos : 0 < (β : ℝ) * a * (flowG L β * chiReal L β / a) := by
    rw [hDeq]; positivity
  have hSfin := susceptibility_lt_top hβ
  have hSreal : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal hSfin.ne]
  have hrb := Auxiliary1005.real_bound (m := m) hζpos hGpos hχpos hβhalf hB'
  have hr1 : ((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m *
      (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) ≤ (2 * |M|) ^ m * |Cp| := by
    calc _ = |Cp| * (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m *
          zetaReal L β ^ ((m : ℝ) / 2)) := by ring
      _ ≤ |Cp| * (2 * |M|) ^ m := mul_le_mul_of_nonneg_left hrb (abs_nonneg _)
      _ = _ := by ring
  have hx : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ), x ∉ A →
      ∫⁻ ω, ∑' v : clusterOff A ω x, ENNReal.ofReal
        ((pivotalDist (closeAt A ω) x v : ℝ) / (flowG L β * chiReal L β / a)) ^ q
        ∂percolationMeasure L β ≤ susceptibility L β * ENNReal.ofReal Cx := by
    intro A x hxA
    refine (Auxiliary1005.red2 L β A x _ q hq hqm).trans ?_
    rw [Auxiliary1005.red3 L β A x a _ hnχ hapos hDpos m, hDeq]
    have hP : (∫⁻ ω, ∑' v : clusterOff A ω x,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt A ω) x v) ^ m)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
            ENNReal.ofReal (zetaReal L β)) ^ (m + 1))) ^ (1 / 2 : ℝ) :=
      hCp A x
    have h1 : ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) ≤
        ENNReal.ofReal (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hP2 : (∫⁻ ω, ∑' v : clusterOff A ω x,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt A ω) x v) ^ m)
            ∂percolationMeasure L β) ≤ ENNReal.ofReal
            (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
            ENNReal.ofReal ((1 + C1) ^ (1 / 2 : ℝ)) := by
      refine hP.trans ?_
      gcongr
    have hq1 := mul_le_mul_right hP2 (ENNReal.ofReal
      (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m))
    have hDi : 0 ≤ ((β : ℝ) * flowG L β * chiReal L β)⁻¹ := by positivity
    have hZ : 0 ≤ (1 + C1) ^ (1 / 2 : ℝ) := by positivity
    have hP' : 0 ≤ |Cp| * zetaReal L β ^ ((m : ℝ) / 2) := by positivity
    calc _ ≤ susceptibility L β + ENNReal.ofReal
          (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m) * (ENNReal.ofReal
            (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
            ENNReal.ofReal ((1 + C1) ^ (1 / 2 : ℝ))) :=
          add_le_add (Auxiliary47.offMoment_one_le_susceptibility L β A x) hq1
      _ = susceptibility L β * (1 + ENNReal.ofReal
          (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m *
            (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) * (1 + C1) ^ (1 / 2 : ℝ))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hDi _) hP'),
            ENNReal.ofReal_mul (pow_nonneg hDi _)]
          ring
      _ ≤ susceptibility L β * ENNReal.ofReal Cx := by
          refine mul_le_mul_right ?_ _
          rw [hCx, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
          exact add_le_add_right (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hr1 hZ)) _
  have hK := Auxiliary1005.key L hLpos β hβ _ q Cx hx
  unfold Auxiliary367.singlePow Auxiliary367.J Auxiliary367.size Auxiliary367.dist
  rw [Auxiliary1197.single_eq_marked hβ (clockScale L β) (fun x => x ^ m), div_eq_mul_inv Cx]
  simp only [q, ENNReal.rpow_natCast] at hK
  calc _ ≤ (susceptibility L β * (susceptibility L β * ENNReal.ofReal Cx)) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := ENNReal.div_le_div_right hK _
    _ = ENNReal.ofReal (Cx * (flowG L β)⁻¹) := by
        rw [hSreal, ← ENNReal.ofReal_mul hχpos.le, ← ENNReal.ofReal_mul hχpos.le,
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp

structure Moments (L : ℕ) (β : ℝ≥0) (M : ℝ) (Cmom Cpiv : ℕ → ℝ) (N : ℕ) : Prop where
  large : 1 ≤ L
  sub : (β : ℝ≥0∞) < criticalIntensity L
  half : 1/2 ≤ (β : ℝ)
  scale : flowB L β ≤ M
  eta : eta1 L β ≤ 1
  vol : ∀ k : ℕ, 1 ≤ k → k ≤ N →
    (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k
  piv : ∀ m : ℕ, 1 ≤ m → m ≤ N → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
    (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
        (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ m)
      ∂percolationMeasure L β) ≤
    ENNReal.ofReal (Cpiv m * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
      (1 + volumeBiased L β (fun A => Auxiliary367.Z (zetaReal L β) A ^ (m + 1))) ^ (1 / 2 : ℝ)

variable {M : ℝ} {Cmom Cpiv : ℕ → ℝ} {N : ℕ}

theorem Moments.volume (H : Moments L β M Cmom Cpiv N) (k : ℕ) (hk : k+1 ≤ N) :
    volumeBiased L β (fun A => Auxiliary367.Z (zetaReal L β) A ^ k) ≤ ENNReal.ofReal (Cmom (k+1)) :=
  vol_le H.sub k (H.vol (k+1) (by omega) hk)

theorem Moments.pairVol (H : Moments L β M Cmom Cpiv N) (k : ℕ) (hk : 2*k+1 ≤ N) :
    let Z := Auxiliary367.Z (zetaReal L β)
    let B := (2 * (1 + 1) : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (Cmom (2*k+1)) ^ (1 / 2 : ℝ)
    Auxiliary367.pairs L β (fun A B => Z A ^ k + Z B ^ k) ≤ B + B := by
  intro Z B
  have hG := Auxiliary243.flowG_pos H.large H.sub
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using H.sub)
  obtain ⟨_, hm, ha, hb, _⟩ := moment_generator H.large H.sub
  let F := fun A => Z A ^ k
  have hv := (Auxiliary84.attachment_marginal_bounds H.sub hG H.large hm).2 F
  have hV : volumeBiased L β (fun A => F A ^ 2) ≤ ENNReal.ofReal (Cmom (2*k+1)) := by
    simp only [F, ← pow_mul, mul_comm k 2]
    exact H.volume _ hk
  have hN := (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  change Auxiliary415.pairNum L β (fun A B => F A + F B) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ _
  rw [Auxiliary415.pairNum_add H.sub (fun A _ => F A) (fun _ B => F B), ENNReal.add_div]
  unfold Auxiliary415.pairNum
  rw [ha F, hb F (Auxiliary416.Z_shift_inv _ _),
    Auxiliary416.mul_div_cancel_left_ennreal _ hN ENNReal.ofReal_ne_top]
  suffices ∀ a : ℝ≥0∞, a ≤ (2 * (1 + eta1 L β)) ^ (1 / 2 : ℝ) *
      volumeBiased L β (fun A => F A ^ 2) ^ (1 / 2 : ℝ) → a ≤ B from
    add_le_add (this _ hv) (this _ hv)
  intro a h
  exact h.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (mul_le_mul_right (add_le_add_right H.eta _) _) (by norm_num))
    (ENNReal.rpow_le_rpow hV (by norm_num)))

theorem rate_bound (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (Cmom : ℕ → ℝ) :
    ∃ D > (0:ℝ), ∀ {L β Cpiv N}, Moments L β M Cmom Cpiv N → 2*k+1 ≤ N →
      Auxiliary367.pairs L β (fun A B =>
        Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ k) ≤ ENNReal.ofReal D := by
  obtain ⟨C, h⟩ := rate_moment k hk
  let d := ENNReal.ofReal (|C| * |M| ^ k) * (1 + 1 : ℝ≥0∞) ^ (1/2:ℝ) *
    (1 + ENNReal.ofReal (Cmom (2*k+1))) ^ (1/2:ℝ)
  have hd : d ≠ ⊤ := by unfold d; finiteness
  refine ⟨d.toReal + 1, by positivity, ?_⟩
  intro L β Cpiv N H hN
  have hG := Auxiliary243.flowG_pos H.large H.sub
  have hB : 0 ≤ flowB L β := by unfold flowB; positivity
  refine (h L H.large β H.sub H.half).trans (le_trans (b := d) ?_
    ((ENNReal.ofReal_toReal hd).ge.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))))
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hB (H.scale.trans (le_abs_self _)) _)
      (pow_nonneg hB _) (abs_nonneg _)))
    (ENNReal.rpow_le_rpow (add_le_add_right H.eta _) (by norm_num)))
    (ENNReal.rpow_le_rpow (add_le_add_right (H.volume _ hN) _) (by norm_num))

theorem pair_moments (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (Cmom Cpiv : ℕ → ℝ) :
    ∃ C > (0:ℝ), ∀ {L β N}, Moments L β M Cmom Cpiv N → 2*k+2 ≤ N →
      Auxiliary367.pairs L β (fun A B => Auxiliary367.Z (zetaReal L β) A ^ k + Auxiliary367.Z (zetaReal L β) B ^ k)
        ≤ ENNReal.ofReal C ∧ Auxiliary367.singlePow L β k ≤ ENNReal.ofReal (C / flowG L β) := by
  let B := (2 * (1 + 1) : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (Cmom (2*k+1)) ^ (1 / 2 : ℝ)
  let C1 := 1 + |Cmom (k+2)|
  let V := 1 + (2 * |M|) ^ k * |Cpiv k| * (1 + C1) ^ (1 / 2 : ℝ)
  have hB : B + B ≠ ⊤ := by unfold B; finiteness
  have hV : 0 < V := by unfold V C1; positivity
  refine ⟨(B + B).toReal + V, by positivity, ?_⟩
  intro L β N H hN
  have hG := Auxiliary243.flowG_pos H.large H.sub
  refine ⟨(H.pairVol k (by omega)).trans ((ENNReal.ofReal_toReal hB).ge.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hV.le))), ?_⟩
  have h1 : Cmom (k+2) ≤ C1 := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : 0 < C1 := by unfold C1; positivity
  exact (single_moment hk h2 H.large H.sub H.half H.scale
    ((H.vol (k+2) (by omega) (by omega)).trans h1) (H.piv k hk (by omega))).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left ENNReal.toReal_nonneg) hG.le))

open Auxiliary367 in

private theorem cutoff {L r : ℕ} {β : ℝ≥0} [NeZero r] (hr : 2 ≤ r) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (b : Bool) {P C D c : ℝ} (hP : 0 < P) (hC : 0 < C)
    (hD : 0 < D) (hc : 0 < c) {j : ℝ} (hd : 0 < j) (hd1 : j ≤ 1)
    (hG : c * j ≤ flowG L β) {m : ℕ} (hm : 3 ≤ alpha r * m)
    (hp : pairSq L β ≤ ENNReal.ofReal (P * j ^ (1 + 1/250 : ℝ)))
    (hy : pairs L β (fun A B => Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 4) ≤
      ENNReal.ofReal (D))
    (hz : pairs L β (fun A B => Z (zetaReal L β) A ^ ((r+m)*2) + Z (zetaReal L β) B ^ ((r+m)*2)) ≤
      ENNReal.ofReal C)
    (hs : singlePow L β ((r+m)*2) ≤ ENNReal.ofReal (C / flowG L β)) :
    let B := bound r P C D c
    let d := j
    pairSq L β < ⊤ ∧ moment L β r b < ⊤ ∧ 2 ≤ B ∧
      d⁻¹ * (moment L β r b).toReal ≤ B * d ^ (-(r : ℝ) * alpha r - 1) * (pairSq L β).toReal + B * d ∧
      2 * d⁻¹ * (moment L β r b).toReal ≤ B * d ^ (kappa / 16) := by
  let d := j
  let R := ENNReal.ofReal (d ^ (-alpha r))
  have ha : 0 < alpha r := by unfold alpha kappa; positivity
  have hR : 1 ≤ R :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr ha.le))
  have ht : 1 ≤ R ^ m * ENNReal.ofReal (d ^ 3) := by
    unfold R
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.one_le_ofReal, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast, ← Real.rpow_add hd]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num; linarith)
  have hRr : R^r = ENNReal.ofReal (d ^ (-(r : ℝ) * alpha r)) := by
    unfold R
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hd.le,
      show -alpha r * (r : ℝ) = -(r : ℝ) * alpha r by ring]
  apply scalar hP hC hD hc hd hd1 hG _ _ hp
  apply (estimate hb ((mul_pos hc hd).trans_le hG) hn hr b R _ hR m ht
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).trans
  rw [hRr, pair_eq, pair_eq]
  exact mul_le_mul_left (add_le_add (add_le_add le_rfl (mul_le_mul_left
    (add_le_add hz (mul_le_mul_left hy _)) _)) (mul_le_mul_left hs _)) _

open Auxiliary367 in
/-- The chord part of the seed estimate. No cut in susceptibility time is
needed. Compare the switched moment to j and only then divide by the coupling. -/
theorem chord_bound (r : ℕ) [NeZero r] (hr : 2 ≤ r) (M c₀ C₀ : ℝ)
    (hc : 0 < c₀) (hC₀ : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, ∃ K > (0:ℝ), ∀ {L β N j}, Moments L β M Cmom Cpiv N → J ≤ N →
    0 < j → j ≤ 1 → c₀ ≤ flowG L β → c₀ * j ≤ flowLambda L β →
    pairs L β (fun A B => Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
    ∀ i : Fin r, i ≠ 0 → ∀ e (v w : Fin r), v ≠ w →
    Auxiliary155.mass L β 0 (Auxiliary155.chordTerm L (Auxiliary155.seedMarks i e) v w) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * Auxiliary155.seedNorm L β r e *
        (K * j ^ (kappa / 16))) := by
  have ha : 0 < alpha r := by unfold alpha kappa; positivity
  obtain ⟨m,hm⟩ := exists_nat_ge (3 / alpha r)
  have hm' : 3 ≤ alpha r * m := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hm
  obtain ⟨D,hD,hY⟩ := rate_bound 4 (by decide) M Cmom
  obtain ⟨C,hC,hp⟩ := pair_moments ((r+m)*2) (by omega) M Cmom Cpiv
  refine ⟨max 9 (2*((r+m)*2)+2), c₀⁻¹ * bound r C₀ C D c₀,
    mul_pos (inv_pos.mpr hc) (bound_pos r hC₀ hC hD hc), ?_⟩
  intro L β N j H hN hj hj1 hG0 hl hsq i hi e v w hvw
  have hb : 0 < β := NNReal.coe_pos.mp (by linarith only [H.half])
  have hG := hc.trans_le hG0
  have hd := (mul_pos hc hj).trans_le hl
  have hn := clock_pos H.large hb hG H.sub
  obtain ⟨hz, hs⟩ := hp H (by omega)
  have hG' := (mul_le_of_le_one_right hc.le hj1).trans hG0
  obtain ⟨_,hmf,_,_,hend⟩ := cutoff hr H.sub hn e.isSome hC₀ hC hD hc hj hj1 hG' hm'
    (by rw [pairSq_eq]; exact hsq) (hY H (by omega)) hz hs
  -- The rerooting and cut are those of CycleGeneratorChordBound.
  obtain ⟨cut⟩ := cut_exists hi hvw
  have hi' : cut.t ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) cut.lt)
  have he : raw L β cut.t cut.k e.isSome / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * switched L β cut.t cut.k e.isSome := by
    have h := two_seeded_cycle_switching_of_inputs @switching_lemma
      resolved_two_contact_mass_and_marginal @pivotal_path_order L H.large β hb H.sub r hr cut.t hi'
      (fun _ A B _ _ _ _ => wt L (ENNReal.ofReal (flowG L β * chiReal L β))
        (zetaReal L β) e.isSome A B)
      (fun _ _ _ _ _ _ => measurable_const) cut.k 0 (Fin.zero_le _) cut.lt
    dsimp only at h
    have hn' := hn
    unfold clockScale switchingFactor at hn'
    simp only [ENNReal.ofReal_inv_of_pos (pow_pos hn' (r-2))] at h
    exact h
  obtain ⟨hcf,hch⟩ := chord_control H.sub hn hd hG cut e hmf he
  have hbc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using H.sub
  have hχ := chiReal_pos hbc
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hbc)
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hnorm : 0 < Auxiliary155.seedNorm L β r e := by unfold Auxiliary155.seedNorm; split <;> positivity
  simp only [Auxiliary155.mass_eq_rootBracket, Auxiliary155.chordTerm, Auxiliary155.markedWeight, Auxiliary155.seedMarks]
  apply Auxiliary155.mass_le_of_div_le hcf (mul_pos (mul_pos hG hχ) hnorm)
  refine hch.trans ?_
  rw [mul_assoc c₀⁻¹]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hend (inv_pos.mpr hc).le)
  have hl' := one_div_le_one_div_of_le (mul_pos hc hj) hl
  rw [one_div, one_div, mul_inv] at hl'
  linarith only [mul_le_mul_of_nonneg_right hl' (ENNReal.toReal_nonneg
    (a := moment L β r e.isSome))]

end
end Auxiliary2654
end Z6
