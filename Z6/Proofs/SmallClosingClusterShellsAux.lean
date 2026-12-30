module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.PairNormalizedContactMoment
import Z6.Assembly.ShapeScoreUntruncated
import Z6.Assembly.ShapeScoreWeighted
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Proofs.TripleContactPairMoments
import Z6.Foundations.Brackets
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivity
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux2
public import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ExplorationScore
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.FutureWiredSeedTupleDomination
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Assembly.PhiBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumePairMomentUpper
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.Generator
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.StoppedFutureVolumeMarks
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
import Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import Z6.Evolution.StoppedTreeNormalizedVolumeBound
import Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution

/-!
# Pair estimates on the full history range
The pair tail theorem assumes a smaller tolerance. We use the score argument directly, which only
needs the full window.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6.Auxiliary1297

private theorem rate
    (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
        pair (fun A C => Y A C ^ j) ≤
          ENNReal.ofReal (C₁ * flowB L β ^ j) *
            (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cw, hCw⟩ := shape_score_weighted (4 * j) (by omega)
  obtain ⟨Cs, hCs⟩ := shape_score_untruncated (2 * j) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hwindow⟩ :=
    stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let Dw := ENNReal.ofReal (max Cw 0 * (5 : ℝ) ^ (2 * j))
  let Ds := ENNReal.ofReal (max Cs 0 * (5 : ℝ) ^ (2 * j))
  let c := (2 * (1 + Ds)) ^ (1 / 2 : ℝ)
  let e := (2 : ℝ≥0∞) ^ (2 * j + 1) * Dw
  let q := ENNReal.ofReal ((2 : ℝ) ^ (j - 1))
  let C := q * (c + (e + (1 + c)))
  have hCtop : C ≠ ⊤ := by
    dsimp [C, c, e, q, Dw, Ds]
    finiteness
  refine ⟨C.toReal, max Lw 1, ?_⟩
  intro L hL T history β hβ ht hT G χ pair Y Z z
  have hL₁ := (le_max_right Lw 1).trans hL
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    have hn : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
    linarith
  have hbl := ((hwindow L ((le_max_left Lw 1).trans hL) T history).2.2 β hβ hhalf hT).1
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

-- Assemble the volume induction as in CappedCycleExcludedEvenShapes.
private theorem vol (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ k : ℕ, k ≤ n →
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
          ENNReal.ofReal C := by
  have h_future_volume_error_norms := future_volume_error_norms_of_inputs
    @future_volume_terminal_derivative @future_volume_semigroup_mean @future_volume_sprinkling
    @moment_generator
  have h_future_fourier_mark_transport := fun L hL s t => @future_fourier_mark_transport_of_inputs
    @future_volume_terminal_derivative @phi_time_derivative_rayleigh @future_volume_semigroup_mean
    @phi_bounds L hL s t
  have h_future_volume_transport := future_volume_transport_of_inputs
    @future_volume_semigroup_mean @future_volume_sprinkling @future_volume_terminal_derivative
    h_future_volume_error_norms h_future_fourier_mark_transport
  have h_future_distinct_seed_mean_mass := fun L hL s t => @future_distinct_seed_mean_mass_of_inputs
    @moment_generator L hL s t
  have h_future_seed_pair_mass_error := future_seed_pair_mass_error_of_inputs
    @future_wired_seed_tuple_domination h_future_distinct_seed_mean_mass h_future_volume_transport
    @moment_generator stopped_scale_window
  have h_future_wired_seed_pair_comparison := future_wired_seed_pair_comparison_of_inputs
    @future_wired_seed_tuple_domination h_future_distinct_seed_mean_mass h_future_seed_pair_mass_error
  have h_stopped_future_volume_marks := stopped_future_volume_marks_of_inputs
    stopped_scale_window h_future_volume_transport
  have h_future_volume_pair_moment_upper := future_volume_pair_moment_upper_of_inputs
    h_future_wired_seed_pair_comparison h_stopped_future_volume_marks
  have h_stopped_tree_normalized_volume_bound := stopped_tree_normalized_volume_bound_of_inputs
    @exploration_score stopped_scale_window
  have h_future_seed_volume_moment_bound := future_seed_volume_moment_bound_of_inputs
    @future_volume_exterior_formula @future_volume_sprinkling stopped_scale_window
    h_stopped_tree_normalized_volume_bound
  have h_future_seed_moment_remainder_pairs := future_seed_moment_remainder_pairs_of_inputs
    h_future_seed_volume_moment_bound @first_second_attach_rate_bounds @moment_generator
    stopped_scale_window
  have h_stopped_pair_volume_moment_bounds := stopped_pair_volume_moment_bounds_of_inputs
    h_future_volume_pair_moment_upper h_future_seed_volume_moment_bound
    h_future_seed_moment_remainder_pairs h_future_volume_transport stopped_scale_window
  have h_stopped_crude_volume_moment_induction := stopped_crude_volume_moment_induction_of_inputs
    @normalized_volume_moment_evolution h_stopped_pair_volume_moment_bounds stopped_scale_window
  have h_stopped_low_normalized_volume_moments := stopped_low_normalized_volume_moments_of_inputs
    @normalized_volume_moment_evolution @first_second_attach_rate_bounds stopped_scale_window
    @marked_attachment_means @moment_generator h_stopped_crude_volume_moment_induction
  have h_stopped_single_future_volume_mark_evolution := stopped_single_future_volume_mark_evolution_of_inputs.{0}
    @merger_generator_deriv h_future_volume_transport h_stopped_low_normalized_volume_moments
    stopped_scale_window h_stopped_future_volume_marks @box_truncation
    @subcritical_uniform_integrability
  have h_stopped_refined_pair_volume_moment_bound := stopped_refined_pair_volume_moment_bound_of_inputs
    h_stopped_single_future_volume_mark_evolution h_future_volume_pair_moment_upper
    h_future_seed_volume_moment_bound h_future_seed_moment_remainder_pairs @moment_generator
    stopped_scale_window
  have h_stopped_volume_moment_final_induction := stopped_volume_moment_final_induction_of_inputs
    h_stopped_refined_pair_volume_moment_bound @normalized_volume_moment_evolution
    h_stopped_low_normalized_volume_moments stopped_scale_window
  have h_stopped_normalized_volume_moments := stopped_normalized_volume_moments_of_inputs
    h_stopped_volume_moment_final_induction
  obtain ⟨C,hC,N,H⟩ := h_stopped_normalized_volume_moments (n+1) δ M c₀ K K' hc₀ hc₁
  refine ⟨C,hC,N,?_⟩
  intro L hL T Ht β hb hs ht k hk
  obtain ⟨_,h,e⟩ := H L hL T Ht β hb hs ht (k+1) (by omega) (by omega)
  exact e.trans_le (ENNReal.ofReal_le_ofReal h)

abbrev X := Fin 6 → ℤ
abbrev Ω := Bond → Bool
noncomputable abbrev Y (L : ℕ) (β : ℝ≥0) (A H : Set X) :=
  mergeRate L A H / ENNReal.ofReal (flowG L β * chiReal L β)
noncomputable abbrev cost (L : ℕ) (β : ℝ≥0) (m : ℕ) (A H : Set X) :=
  Y L β A H ^ 2 + (1 + ENNReal.ofReal (normalizedVolume L β A) ^ m)

theorem pair_cost (m : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → Auxiliary415.pairNum L β (cost L β m) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal D := by
  obtain ⟨U,N,H⟩ := rate 2 (by decide) δ M c₀ K K' hc hc'
  obtain ⟨V,_,N',H'⟩ := vol (2*m+4) δ M c₀ K K' hc hc'
  let D := ENNReal.ofReal (|U| * M^2) * (1+1 : ℝ≥0∞) ^ (1/2 : ℝ) *
    (1 + ENNReal.ofReal V) ^ (1/2 : ℝ) +
    (1 + (2 * (1+1) : ℝ≥0∞) ^ (1/2 : ℝ) * ENNReal.ofReal V ^ (1/2 : ℝ))
  refine ⟨D.toReal, ENNReal.toReal_nonneg, N+N'+⌈c₀⁻¹⌉₊+1, ?_⟩
  intro L hL T ht b hb hs hT
  have hL1 : 1 ≤ L := by omega
  have hG := Auxiliary226.flow_pos hL1 hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hζ := Auxiliary214.zetaReal_pos' hb
  have h1 := (Auxiliary242.lambda_le_one hL1 (by omega) ht hb hs hT).2
  have hs' := Auxiliary269.one_le_entryS0 hL1
  obtain ⟨_,_,_,he,hB⟩ := ht.1.2.2.2 b b.coe_nonneg (by simpa) (by linarith) hT
  have he1 : eta1 L b ≤ 1 := by
    rw [Real.toNNReal_coe] at he
    exact (le_add_right (le_add_right le_rfl)).trans (he.trans (ENNReal.ofReal_le_one.mpr h1))
  have hB0 : 0 ≤ flowB L b := by unfold flowB; positivity
  have hv := H' L (by omega) T ht b hb hs hT
  have hz := (Auxiliary1005.zbound hb hζ rfl 3).trans_le (hv 4 (by omega))
  have hU : U * flowB L b ^ 2 ≤ |U| * M ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self U) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 2) (abs_nonneg _))
  obtain ⟨_,hm,hl,_⟩ := moment_generator hL1 hb
  obtain ⟨hmean,hcs⟩ := Auxiliary84.attachment_marginal_bounds hb hG hL1 hm
  have hN := (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ 2))).ne'
  have hleft (f : Set X → ℝ≥0∞) :
      Auxiliary415.pairNum L b (fun A _ => f A) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) =
      volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) * f A) :=
    (congrArg (· / _) (hl f)).trans (Auxiliary415.mul_div_cancel_left_ennreal _ hN ENNReal.ofReal_ne_top)
  have hone := hleft (fun _ => 1)
  simp only [mul_one, hmean] at hone
  have hDt : D ≠ ⊤ := by unfold D; finiteness
  rw [ENNReal.ofReal_toReal hDt]
  unfold cost D
  rw [Auxiliary415.pairNum_add hb, Auxiliary415.pairNum_add hb, ENNReal.add_div, ENNReal.add_div, hone,
    hleft (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ m)]
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  refine add_le_add ((H L (by omega) T ht b hb hs hT).trans ?_)
    (add_le_add le_rfl ((hcs _).trans ?_))
  · exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hU)
      (ENNReal.rpow_le_rpow (add_le_add le_rfl he1) hh)) (ENNReal.rpow_le_rpow (add_le_add le_rfl hz) hh)
  · simp only [← pow_mul]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (add_le_add le_rfl he1)) hh)
      (ENNReal.rpow_le_rpow (hv (m*2) (by omega)) hh)

noncomputable abbrev S (L : ℕ) (b : ℝ≥0) (f : Ω → Set X → Set X → X → X → ℝ≥0∞) :=
  rootBracket L b (fun ω A =>
    ∑' B : {B : Set X // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) *
      ∑' u : A, ∑' x : B.val, ENNReal.ofReal (interaction L (x.val - u.val)) *
        ∑' v : B.val, f ω A B x v) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2)

-- Adapt the exterior disintegration in JoiningPairMomentsAndPowerTails,
-- retaining the volume cutoff in each row.
private theorem expose {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (cond : ∀ (A : Finset X) (E : Set Ω), MeasurableSet E →
      percolationMeasure L b ({ω | cluster ω 0 = (A : Set X)} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L b {ω | cluster ω 0 = (A : Set X)} * percolationMeasure L b (closeAt A ⁻¹' E))
    (h : ℝ) (F : ℕ → ℝ≥0∞) (C : ℝ) (hc : 0 ≤ C)
    (bound : ∀ (A : Finset X) (x : X), x ∉ A →
      (∫⁻ ω, ∑' v : clusterOff A ω x, if normalizedVolume L b (clusterOff A ω x) ≤ h then
        F (pivotalDist (closeAt A ω) x v) else 0 ∂percolationMeasure L b) ≤
          ENNReal.ofReal C * susceptibility L b) :
    S L b (fun ω _ B x v => if normalizedVolume L b B ≤ h then F (pivotalDist ω x v) else 0) ≤
      ENNReal.ofReal (C * (flowG L b)⁻¹) := by
  let g (ω : Ω) (B : Set X) (x : X) := ∑' v : B,
    if normalizedVolume L b B ≤ h then F (pivotalDist ω x v) else 0
  let R (A : Finset X) (η : Ω) := ∑' x : {x : X // x ∉ A},
    ENNReal.ofReal (attachWeight L A x) * g η (cluster η x) x
  have mg (x : X) : Measurable fun η => g η (cluster η x) x := by
    have hm : Measurable fun η => normalizedVolume L b (cluster η x) :=
      (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).ennreal_toReal.div_const _
    have he (η : Ω) : g η (cluster η x) x =
        ∑' v : X, {ω : Ω | v ∈ cluster ω x}.indicator
          (fun ω => if normalizedVolume L b (cluster ω x) ≤ h then F (pivotalDist ω x v) else 0) η := by
      unfold g
      rw [tsum_subtype (cluster η x) (fun v => if normalizedVolume L b (cluster η x) ≤ h then
        F (pivotalDist η x v) else 0)]
      rfl
    simp_rw [he]
    refine Measurable.tsum fun v => Measurable.indicator ?_ ((Bridge.measurable_cluster x)
      (measurableSet_mem v))
    exact Measurable.ite (measurableSet_le hm measurable_const)
      ((measurable_of_countable F).comp (Auxiliary107.pivotalDist_measurable x v)) measurable_const
  have mR (A : Finset X) : Measurable (R A) :=
    Measurable.tsum fun x => measurable_const.mul (mg x)
  have hG := Auxiliary226.flow_pos hL hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hs := (susceptibility_lt_top hb).ne
  have hD := (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ 2))).ne'
  unfold S rootBracket
  rw [Auxiliary530.lintegral_root_decomp hb cond R mR _ (by
    intro ω A ha
    dsimp only
    rw [ENNReal.tsum_mul_left, Auxiliary415.mul_div_cancel_left_ennreal _
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' (by rw [ha]; simp)]
    let f (B : Set X) := ∑' u : (A : Set X), ∑' x : B,
      ENNReal.ofReal (interaction L (x.val - u.val)) * g ω B x
    rw [ha]
    refine (tsum_congr_set_coe f (Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A ha).symm).trans ?_
    refine (tsum_congr fun B : clustersOff A ω => Auxiliary530.sum_attach L A B.val (g ω B.val)).trans ?_
    rw [Auxiliary49.tsum_clustersOff_vertices A ω (fun B x => ENNReal.ofReal (attachWeight L A x) * g ω B x)]
    exact tsum_congr fun x => congrArg (_ * ·) (tsum_congr fun v => by
      rw [Auxiliary530.pivotalDist_closeAt ω A ha x.2]))]
  rw [ENNReal.div_le_iff hD ENNReal.ofReal_ne_top]
  have eq : ENNReal.ofReal (C * (flowG L b)⁻¹) * ENNReal.ofReal (flowG L b * chiReal L b ^ 2) =
      susceptibility L b * (ENNReal.ofReal C * susceptibility L b) := by
    rw [← ENNReal.ofReal_mul (by positivity), show C * (flowG L b)⁻¹ * (flowG L b * chiReal L b ^ 2) =
      chiReal L b * (C * chiReal L b) by field_simp,
      ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_mul hc]
    simp only [chiReal, Real.toNNReal_coe, ENNReal.ofReal_toReal hs]
  rw [eq]
  conv_rhs => lhs; rw [show susceptibility L b = _ from
    lintegral_comp_cluster_eq_tsum hb (fun A => (A.encard : ℝ≥0∞))]
  rw [← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro A
  dsimp only
  rw [mul_assoc]
  apply mul_le_mul_right
  have hm (x : {x : X // x ∉ A}) := (mg x).comp (measurable_closeAt A)
  unfold R
  rw [lintegral_tsum (f := fun (x : {x : X // x ∉ A}) ω =>
    ENNReal.ofReal (attachWeight L A x) * g (closeAt A ω) (cluster (closeAt A ω) x) x)
    (μ := percolationMeasure L b) (fun x => (measurable_const.mul (hm x)).aemeasurable)]
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  refine le_trans ?_ (mul_le_mul_left (Auxiliary47.attachWeight_tsum_le_card hL A) _)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (bound A x x.2)
  rw [clusterOff_of_notMem x.2]

noncomputable abbrev scale (L : ℕ) (b : ℝ≥0) (h : ℝ) := flowB L b * Real.sqrt h
noncomputable abbrev W (L : ℕ) (b : ℝ≥0) (h q : ℝ) (ω : Ω) (_ : Set X) (B : Set X) (x v : X) :=
  if normalizedVolume L b B ≤ h then
    ENNReal.ofReal (((pivotalDist ω x v : ℝ) / clockScale L b / scale L b h) ^ q) else 0

private theorem power_exp (q : ℝ) (hq : 0 ≤ q) :
    ∃ D > (0 : ℝ), ∀ x : ℝ, 0 ≤ x → x ^ q ≤ D * Real.exp (x / 16) := by
  let m := ⌈q⌉₊
  refine ⟨1 + m.factorial * (4 / (1/4 : ℝ)) ^ m, by positivity, ?_⟩
  intro x hx
  rw [add_mul, one_mul]
  rcases le_total x 1 with h | h
  · exact le_add_of_le_of_nonneg ((Real.rpow_le_one hx h hq).trans
      (Real.one_le_exp (by positivity))) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
      ((Auxiliary529.pow_le_factorial_mul_exp (1/4) x (by norm_num) hx m).trans_eq ?_))
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil _)
    · congr 2
      ring

private theorem exponent_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b) (hb' : 1/2 ≤ (b : ℝ)) (ha : 0 < switchingFactor L b)
    {h : ℝ} (hh : 0 < h) (d : ℕ) :
    (d : ℝ) / clockScale L b / scale L b h / 16 ≤
      (b : ℝ) * switchingFactor L b * d / (4 * Real.sqrt (2 * (h * zetaReal L b))) := by
  have hz := Auxiliary214.zetaReal_pos' hb
  have hc := Auxiliary214.chiReal_pos' hb
  have hB : 0 < flowB L b := by unfold flowB flowV; positivity
  have e := Auxiliary529.ratio_eq_B_mul _ _ _ _ d (h * zetaReal L b) hG hc hz ha (by positivity)
  rw [mul_div_cancel_right₀ _ hz.ne'] at e
  change (d : ℝ) / (clockScale L b * Real.sqrt h) =
    flowB L b * (switchingFactor L b * d / Real.sqrt (h * zetaReal L b)) at e
  have ee : (d : ℝ) / clockScale L b / scale L b h =
      switchingFactor L b * d / Real.sqrt (h * zetaReal L b) := by
    rw [scale, mul_comm (flowB L b), ← div_div, div_div (d : ℝ), e, mul_div_cancel_left₀ _ hB.ne']
  rw [ee]
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have ht : 0 < Real.sqrt (h * zetaReal L b) := by positivity
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  have h2 : Real.sqrt 2 ≤ 4 * (b : ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ switchingFactor L b * d by positivity)]

theorem single_bound (q : ℝ) (hq : 0 ≤ q) :
    ∃ C > (0 : ℝ), ∀ {L : ℕ}, 1 ≤ L → ∀ {b : ℝ≥0}, (b : ℝ≥0∞) < criticalIntensity L →
    1/2 ≤ (b : ℝ) →
    (∀ (A : Finset X) (E : Set Ω), MeasurableSet E →
      percolationMeasure L b ({ω | cluster ω 0 = (A : Set X)} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L b {ω | cluster ω 0 = (A : Set X)} * percolationMeasure L b (closeAt A ⁻¹' E)) →
    (∀ (U : Finset X) (u : X) (R : ℝ), 2 ≤ R →
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff U ω u,
          ENNReal.ofReal (Real.exp ((b : ℝ) * switchingFactor L b * pivotalDist (closeAt U ω) u v /
            (4 * Real.sqrt R))) ∂percolationMeasure L b) ≤
      ENNReal.ofReal (2 * Real.exp 1) * offMoment L b U 1 u) →
    ∀ h : ℝ, 0 < h → S L b (W L b h q) ≤ ENNReal.ofReal (C * (flowG L b)⁻¹) := by
  obtain ⟨D,hD,hd⟩ := power_exp q hq
  refine ⟨D * (2 * Real.exp 1), by positivity, ?_⟩
  intro L hL b hb hb' cond hp h hh
  have ha := Auxiliary529.switchingFactor_pos L b hL (by linarith)
  have hz := Auxiliary214.zetaReal_pos' hb
  have hG := Auxiliary226.flow_pos hL hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hn : 0 < clockScale L b := by unfold clockScale; positivity
  have hs : 0 < scale L b h := by unfold scale flowB flowV; positivity
  refine expose hL hb cond h (fun d => ENNReal.ofReal (((d : ℝ) / clockScale L b /
    scale L b h) ^ q)) _ (by positivity) ?_
  intro A x hx
  let R := max 2 (2 * (h * zetaReal L b))
  let E := {ω : Ω | ((clusterOff A ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}
  have hE : MeasurableSet E := measurableSet_le
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)) measurable_const
  rw [ENNReal.ofReal_mul hD.le, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right ((hp A x R (le_max_left _ _)).trans
    (mul_le_mul_right (Auxiliary49.offMoment_one_le_susceptibility L b A x hx) _)) _)
  rw [← lintegral_indicator hE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_clusterOff_finite hb A x] with ω hω
  by_cases hz' : normalizedVolume L b (clusterOff A ω x) ≤ h
  · let B := clusterOff A ω x
    have htop : (B.encard : ℝ≥0∞) ≠ ⊤ := by simp [B, hω.encard_lt_top.ne]
    have h1 : 1 ≤ (B.encard : ℝ≥0∞) := by
      have h1 : 1 ≤ B.encard := Set.one_le_encard_iff_nonempty.2 ⟨x, hx, mem_cluster_self _ _⟩
      exact_mod_cast ENat.toENNReal_le.2 h1
    have hm := (div_le_iff₀ hz).mp hz'
    have h2 : 1 ≤ h * zetaReal L b := by
      simpa using (ENNReal.toReal_mono htop h1).trans hm
    have hr : R = 2 * (h * zetaReal L b) := max_eq_right (by linarith)
    have hmem : ω ∈ E := by
      change (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R
      rw [← ENNReal.ofReal_toReal htop, hr]
      exact ENNReal.ofReal_le_ofReal (hm.trans (by linarith))
    rw [Set.indicator_of_mem hmem, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun v => ?_
    dsimp only
    rw [ite_eq_left hz', ← ENNReal.ofReal_mul hD.le, hr]
    exact ENNReal.ofReal_le_ofReal ((hd _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_le hb hG hb' ha hh _)) hD.le))
  · simp [hz']

theorem S_mono {L : ℕ} {b : ℝ≥0} {f g : Ω → Set X → Set X → X → X → ℝ≥0∞}
    (h : ∀ ω A H x v, f ω A H x v ≤ g ω A H x v) : S L b f ≤ S L b g := by
  apply ENNReal.div_le_div_right
  apply Auxiliary532.rb_mono
  intro ω A
  refine tsum_le_tsum fun H => mul_le_mul_right (tsum_le_tsum fun _ => tsum_le_tsum fun x =>
    mul_le_mul_right (tsum_le_tsum fun v => ?_) _) _
  exact h ω A H x v

theorem S_mul (L : ℕ) (b : ℝ≥0) (c : ℝ) (f : Ω → Set X → Set X → X → X → ℝ≥0∞) :
    S L b (fun ω A H x v => ENNReal.ofReal c * f ω A H x v) = ENNReal.ofReal c * S L b f := by
  unfold S
  rw [← mul_div_assoc, ← Auxiliary532.rb_const_mul L b _ ENNReal.ofReal_ne_top]
  congr 2
  funext ω A
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal c)]
  apply congrArg ((A.encard : ℝ≥0∞) * ·)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm]

theorem S_add {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : Set X → Set X → ℝ≥0∞) (g : Ω → Set X → Set X → X → X → ℝ≥0∞) :
    S L b (fun ω A H x v => F A H + g ω A H x v) =
      Auxiliary415.pairNum L b F / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) + S L b g := by
  let Q (A H : Set X) := (A.encard : ℝ≥0∞) * ∑' u : A, ∑' x : H,
    ENNReal.ofReal (interaction L (x.val - u.val)) * ∑' _v : H, F A H
  have hm := (Auxiliary45.aemeasurable_pair_row hb Q).div measurable_encard_cluster.aemeasurable
  unfold S Auxiliary415.pairNum
  rw [← Auxiliary530.one_const_eq_pair, ← ENNReal.add_div]
  unfold rootBracket
  simp only [tsum_add, mul_add, ENNReal.add_div]
  rw [← ENNReal.add_div]
  congr 1
  exact lintegral_add_left' hm _

theorem first {L : ℕ} {b : ℝ≥0} {h q C : ℝ}
    (hs : 0 < scale L b h) (hn : 0 < clockScale L b)
    (bound : S L b (W L b h q) ≤ ENNReal.ofReal (C * (flowG L b)⁻¹)) :
    rootBracket L b (fun ω A =>
      ∑' H : {H : Set X // H ∈ clusters ω ∧ H ≠ A},
        if normalizedVolume L b H ≤ h then
          (A.encard : ℝ≥0∞) * ∑' (x : A) (y : H.val) (v : H.val),
            ENNReal.ofReal (interaction L (y.val - x.val) *
              ((pivotalDist ω y v : ℝ) / clockScale L b) ^ q) else 0) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal (C * (flowG L b)⁻¹ * scale L b h ^ q) := by
  rw [mul_comm _ (scale L b h ^ q), ENNReal.ofReal_mul (Real.rpow_nonneg hs.le q)]
  refine le_trans ?_ (mul_le_mul_right bound _)
  rw [← S_mul]
  apply ENNReal.div_le_div_right
  apply Auxiliary532.rb_mono
  intro ω A
  apply tsum_le_tsum
  intro H
  dsimp only [W]
  split_ifs with hH
  · apply mul_le_mul_right
    refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun v => le_of_eq ?_
    dsimp only
    rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le q),
      ← Real.mul_rpow hs.le (by positivity), mul_div_cancel₀ _ hs.ne']
  · exact zero_le

-- Scaled Young inequality, with the two square inequalities performed
-- pointwise before integrating. The factor 2 uses B ≥ 1/2.
noncomputable abbrev factor (d G B p : ℝ) :=
  (2 : ℝ) ^ (1/p) * d ^ (-1/p) * (B * G ^ (-1/4 : ℝ)) ^ (1/p)

theorem young {d G B p y z s : ℝ} {k m : ℕ} (hd : 0 < d) (hG : 0 < G)
    (hB : 1/2 ≤ B) (hp : 1 ≤ p) (hm : 4*p ≤ m)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 0 ≤ s) :
    y * (z * s ^ k) ≤ factor d G B p *
      (y + d * (y^2 + (1 + z^m)) + d * G * s ^ (4*p*k)) := by
  have hb : 0 < B := by linarith
  have hp' : 0 < p := by linarith
  let D := factor d G B p
  let x := z * s ^ k
  let t := G ^ (1/4 : ℝ) * s ^ ((k : ℝ)*p)
  have hD : 0 < D := by unfold D factor; positivity
  have hD' : D ^ p = d⁻¹ * (2*B) / G ^ (1/4 : ℝ) := by
    unfold D factor
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hd.le, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hp'.ne', div_mul_cancel₀ _ hp'.ne', Real.rpow_one, Real.rpow_one,
      Real.rpow_neg_one, neg_div, Real.rpow_neg hG.le]
    ring
  have hx : x/D ≤ 1 + d * (z ^ p * t) := by
    rcases le_total (x/D) 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (by unfold t; positivity))
    refine le_add_of_nonneg_of_le zero_le_one ((Real.self_le_rpow_of_one_le h hp).trans ?_)
    rw [Real.div_rpow (by unfold x; positivity) hD.le, div_le_iff₀ (by positivity), hD']
    unfold x t
    rw [Real.mul_rpow hz (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2*B by linarith)
      (show 0 ≤ z ^ p * s ^ ((k:ℝ)*p) by positivity)]
  have hz' : (z ^ p) ^ 4 ≤ 1 + z ^ m := by
    rw [← Real.rpow_mul_natCast hz]
    rcases le_total z 1 with h | h
    · exact (Real.rpow_le_one hz h (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · rw [← Real.rpow_natCast z m]
      exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le h (by push_cast; linarith))
  have ht : t^4 = G * s ^ (4*p*k) := by
    unfold t
    rw [mul_pow, ← Real.rpow_mul_natCast hG.le, ← Real.rpow_mul_natCast hs]
    norm_num
    left
    congr 1
    ring
  have ht' : y * (z ^ p * t) ≤ y^2 + (1 + z^m) + G * s ^ (4*p*k) := by
    rw [← ht]
    nlinarith [sq_nonneg (y - z^p*t), sq_nonneg ((z^p)^2 - t^2), sq_nonneg y]
  calc
    _ ≤ y * ((1 + d * (z ^ p * t)) * D) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hx) hy
    _ = D * (y + d * (y * (z^p*t))) := by ring
    _ ≤ D * (y + d * (y^2 + (1 + z^m) + G * s ^ (4*p*k))) := by gcongr
    _ = _ := by unfold D; ring

end Z6.Auxiliary1297
