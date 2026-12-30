module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec2
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
public import Z6.Assembly.ChiBijection
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.GhostPivotalFactorialRecursion
public import Z6.Assembly.ExplorationScore
public import Z6.Assembly.TranscriptScoreMoment
public import Z6.Assembly.ShapeScoreTruncated
public import Z6.Spatial.ShapeScoreUntruncated
public import Z6.Spatial.MarkProfileDerivativeBoundsAux
public import Z6.Evolution.StoppedHistoryAvailability
public import Z6.Evolution.StoppedGrowthLowerBound
public import Z6.Evolution.StoppedReciprocalCoupling
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureVolumeExteriorFormulaAux
public import Z6.Proofs.ShellSeedGrowthLowerBoundAux
public import Z6.Proofs.EarlierClusterAttachmentException
public import Z6.Proofs.PairSmallClusterContactMomentAux
public import Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.SmallSeedBiasedComparison
public import Z6.Proofs.SmallSeedStoppedLikelihoodBound
public import Z6.Proofs.SmallSeedTiltedQueryBounds
public import Z6.Proofs.GhostHittingFreeBoxLimit
public import Z6.Proofs.GhostHittingScoreDerivativeBound
public import Z6.Proofs.GhostHittingIntensityComparison
public import Z6.Proofs.LargeRatePartOfAttachmentShell
public import Z6.Proofs.CommonBoundaryWeightForm
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.PairNormalizedContactMomentAux
import all Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.OddFirstCycleTailAux

/-!
# Odd-first tails on even cycles: the pair term

`ctl_pair_step` bounds the right side of `Z6.Aux5Split.pair_sum_bound` with the rate test `ctlH` by it.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Aux5Split

theorem ctl_analytic
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    {γ : ℝ} (hγ : 0 < γ) (p n : ℕ) (hn : 1 ≤ n) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) :
    ∃ W > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∃ cg > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T,
      EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        1 ≤ L ∧ 0 < flowG L β ∧ flowG L β ≤ 1 ∧ 0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧
        2 ≤ flowLambda L β ^ (-γ) ∧ cg * flowLambda L β ≤ flowG L β ∧
        volumeBiased L β (fun K => ENNReal.ofReal (normalizedVolume L β K) ^ 4) ≤
          ENNReal.ofReal B ∧
        Auxiliary1205.pair L β (Auxiliary1205.tail L β (flowLambda L β ^ (-γ)) n) ≤
          ENNReal.ofReal (chiReal L β ^ 2 *
            (W / (flowG L β * (flowLambda L β ^ (-γ)) ^ p))) := by
  let j := p + n
  have hj : 1 ≤ j := by omega
  obtain ⟨K₁, hK₁, hscore⟩ := Auxiliary1205.pair_score j hj
  obtain ⟨Cs, hCs, hseed⟩ := Auxiliary1205.seed_est M
  obtain ⟨B, hB, Lm, hm⟩ := h_stopped_normalized_volume_moments (4 * j + 5) δ M c₀ K K' hc₀ hc₁
  obtain ⟨cg, hcg, Lg, hgrowth⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  obtain ⟨_, _, Lt, ht⟩ := stopped_history_availability_of_inputs stopped_reciprocal_coupling
    stopped_growth_lower_bound @chi_bijection 0 le_rfl δ M c₀ K K' hc₀ hc₁
  let η := (max (8 * M) 1) ^ (-(1 / γ))
  have hmax : 0 < max (8 * M) 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨Lo, ho⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < min 1 η by unfold η; positivity)
  let R := K₁ * B * M ^ (2 * j)
  let S := Cs * (1 + (8 ^ j) ^ 2 * B)
  let W := B + (R + B) + 2 * (B + (S + S) + (R + B))
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) (Even.pow_nonneg ⟨j, by ring⟩ M)
  have hS : 0 < S := by unfold S; positivity
  have hW : 0 < W := by unfold W; positivity
  refine ⟨W, hW, max B 1, le_max_right _ _, cg, hcg, 1 + Lo + Lt + Lg + Lm,
    fun L hLL T H β hb hsβ hT => ?_⟩
  have hL : 1 ≤ L := by omega
  have hM := H.1.2.2.1
  have hM0 : 0 < M := by linarith only [hM]
  have hh : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [hsβ, Auxiliary269.one_le_entryS0 hL]
  have hBflow := (H.1.2.2.2 _ β.coe_nonneg hh hhalf hT).2.2.2.2
  obtain ⟨hb12, hb2, _⟩ := (ht L (by omega) T H).2 β hb hhalf hT
  have hl := flowLambda_pos hL (show 0 < (β : ℝ) by linarith only [hb12]) hh
  have hg := Auxiliary49.flowG_pos_of_mean_one hb (moment_generator hL hb).2.1
  have hg1 := Auxiliary103.flowG_le_one hL hb hg (moment_generator hL hb).2.1
  obtain ⟨hl1, hlη⟩ := le_min_iff.mp ((Auxiliary269.lambda_le_of_stopped hL H hb hsβ hT).2.trans
    (ho L (by omega) hL))
  obtain ⟨b, hb0, hbβ, hbe⟩ := Auxiliary269.exists_entry_time hL hb hsβ
  let b₀ : ℝ≥0 := ⟨b, by linarith only [hb0]⟩
  have hbc : (b₀ : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_le_ofReal hbβ).trans_lt hh
  have hG := (hgrowth L (by omega) T H b₀ hbc hbe β hb hsβ hT).2.2
  have hglo : cg * flowLambda L β ≤ flowG L β := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hcg.le) hG
    simpa using Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num : (0.287 : ℝ) ≤ 1)
  let x := flowLambda L β ^ (-γ)
  have hx : 8 * M ≤ x := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hl hlη (neg_nonpos.mpr hγ.le))
    unfold η
    rw [← Real.rpow_mul hmax.le, show -(1 / γ) * -γ = 1 by field_simp, Real.rpow_one]
    exact le_max_left _ _
  obtain ⟨hscale, y, hy, hyb, hdiff, hgap⟩ := Auxiliary1205.earlier hL hb hsβ hb12 hg hM hx hBflow
  have hx2 : 2 ≤ x := by linarith only [hx, hM]
  have hx0 : 0 < x := by linarith only [hx2]
  specialize hm L (by omega) T H β hb hsβ hT
  have hv (i : ℕ) (hi : i ≤ 4 * j) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ i) ≤
        ENNReal.ofReal B := by
    obtain ⟨_, h₁, h₂⟩ := hm (i + 1) (by omega) (by omega)
    exact h₂.trans_le (ENNReal.ofReal_le_ofReal h₁)
  have rate := Auxiliary1205.rate_moment hL hb hg hM0 hK₁ hB hscale j (hscore hL hb12 hb)
    ((hm (j + 1) (by omega) (by omega)).2.1)
  have hse (m : ℕ) (hm' : m = 1 ∨ m = 2) :
      ENNReal.ofReal (x ^ j) * Auxiliary1205.avg L β (Auxiliary1205.big L y β x m) ≤
        susceptibility L β * ENNReal.ofReal S := by
    refine hseed hL hb hy hyb hb2 hx0 hgap j m hj (by omega) ?_ hB
      (hv _ (by rcases hm' with rfl | rfl <;> omega))
    intro A ha
    have hz := zero_lt_one.trans_le (one_le_zetaReal hh)
    have hc := chiReal_pos hh
    have hgc := mul_pos hg hc
    exact (Auxiliary1007.F_bounds L hb hyb.le m hm' _ _ _ x x⁻¹ _ hz hgc
      hdiff.symm (by positivity) (by field_simp; linarith only [hx2]) hx0.le
      (by field_simp; exact le_rfl) A ha).1
  have hR : 0 < R := by unfold R; positivity
  have htail := Auxiliary1205.tail_bound hL hb hg hg1 hyb.le hx2 hdiff hj (show p + n = j from rfl) hB hR
    hS (Auxiliary1205.avg_vol hb (hv (2 * j) (by omega))) rate hse
  exact ⟨hL, hg, hg1, hl, hl1, hx2, hglo,
    (hv 4 (by omega)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), htail⟩

/-! ### The law of the sibling statements, and the pair term -/

theorem ctl_sum_law {L : ℕ} {β : ℝ≥0} (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F : LabelledTest g a) :
    exposureSum L β g r
      (fun ω A => (∀ j ∈ g.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
        ∀ j ∈ g.parityClass false,
          (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some j)))
      (Auxiliary164.joEta g) a F =
    exposureSum L β g r (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a F := by
  have h : (fun ω A => (∀ j ∈ g.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
        ∀ j ∈ g.parityClass false,
          (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some j))) = Auxiliary164.joLaw g := by
    funext ω A
    apply propext
    have hm (i : Fin g.n) (b : Bool) : i ∈ g.parityClass b ↔ g.odd i = b := by
      simp [ContactGraph.parityClass]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i hi => h1 i ((hm i true).2 hi),
        fun i j hi hj hij => h2 (by simpa using (hm i true).2 hi) (by simpa using (hm j true).2 hj) hij,
        fun i hi => h3 i ((hm i false).2 hi)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i hi => h1 i ((hm i true).1 hi),
        fun i hi j hj hij => h2 i j ((hm i true).1 hi) ((hm j true).1 hj) hij,
        fun i hi => h3 i ((hm i false).1 hi)⟩
  rw [h]

theorem ctl_pair_step {L : ℕ} {β : ℝ≥0} {γ P W B cg : ℝ} {p t v : ℕ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β)
    (hl1 : flowLambda L β ≤ 1) (hx2 : 2 ≤ flowLambda L β ^ (-γ))
    (hcg : 0 < cg) (hglo : cg * flowLambda L β ≤ flowG L β)
    (hvB : volumeBiased L β (fun K => ENNReal.ofReal (normalizedVolume L β K) ^ 4) ≤
      ENNReal.ofReal B) (hB : 1 ≤ B) (hW : 0 < W)
    (hpair : Auxiliary1205.pair L β (Auxiliary1205.tail L β (flowLambda L β ^ (-γ)) 9) ≤
      ENNReal.ofReal (chiReal L β ^ 2 * (W / (flowG L β * (flowLambda L β ^ (-γ)) ^ p))))
    (hp : P + ((t : ℝ) + 1) + 6 * v * γ ≤ p * γ)
    (da dc : ℕ) (hda : da ≤ 6) (hdc : dc ≤ 6) (m : Fin v → ℕ) (hm : ∀ j, m j ≤ 6)
    (S : Finset (Fin v)) {Uv : ℝ} (hU : 0 ≤ Uv) :
    ENNReal.ofReal Uv * ENNReal.ofReal (flowG L β ^ (-(t : ℤ))) *
      ((∑' A : Finset (Fin 6 → ℤ),
          percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ∑' C : Finset (Fin 6 → ℤ),
            percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
              ((C.card : ℝ≥0∞) * mergeRate L A C) *
              (ENNReal.ofReal (normalizedVolume L β A ^ ((da : ℕ) - (2 : ℤ))) *
                (if flowLambda L β ^ γ ≤ normalizedVolume L β A then 1 else 0) *
                ENNReal.ofReal (normalizedVolume L β C ^ ((dc : ℕ) - (2 : ℤ))) *
                (if flowLambda L β ^ γ ≤ normalizedVolume L β C then 1 else 0) *
                ctlH (ENNReal.ofReal (flowG L β * chiReal L β))
                  (ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)))
                  (mergeRate L A C))) /
        susceptibility L β ^ 2) *
      ∏ j ∈ S, volumeBiased L β (finLift fun A => ENNReal.ofReal
        (normalizedVolume L β A ^ ((m j : ℕ) - (2 : ℤ))) *
          (if flowLambda L β ^ γ ≤ normalizedVolume L β A then 1 else 0)) ≤
      ENNReal.ofReal (Uv * (W * B ^ v / cg ^ (t + 1) * flowLambda L β ^ P)) := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hg := Auxiliary243.flowG_pos hL hb
  set x := flowLambda L β ^ (-γ) with hxdef
  have hx1 : 1 ≤ x := by linarith
  have hlx : flowLambda L β ^ γ = x⁻¹ := by rw [hxdef, Real.rpow_neg hl.le, inv_inv]
  simp only [hlx]
  have hsus : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  set Q := W / (flowG L β * x ^ p) with hQ
  have hF : Auxiliary1205.pair L β (fun A C => ENNReal.ofReal (normalizedVolume L β A ^ ((da : ℕ) - (2 : ℤ))) *
                (if x⁻¹ ≤ normalizedVolume L β A then 1 else 0) *
                ENNReal.ofReal (normalizedVolume L β C ^ ((dc : ℕ) - (2 : ℤ))) *
                (if x⁻¹ ≤ normalizedVolume L β C then 1 else 0) *
                ctlH (ENNReal.ofReal (flowG L β * chiReal L β))
                  (ENNReal.ofReal (flowG L β * chiReal L β * x))
                  (mergeRate L A C)) ≤ ENNReal.ofReal (chiReal L β ^ 2 * Q) := by
    refine le_trans ?_ hpair
    unfold Auxiliary1205.pair
    refine tsum_le_tsum (fun A => ?_)
    gcongr with C
    exact ctl_F_le hL hb hx1 (by omega) (by omega) (by omega) (by omega) A C
  have hdiv : ENNReal.ofReal (chiReal L β ^ 2 * Q) / susceptibility L β ^ 2 = ENNReal.ofReal Q := by
    rw [hsus, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  have hprod : ∏ j ∈ S, volumeBiased L β (finLift fun A => ENNReal.ofReal
        (normalizedVolume L β A ^ ((m j : ℕ) - (2 : ℤ))) *
          (if x⁻¹ ≤ normalizedVolume L β A then 1 else 0)) ≤
      ENNReal.ofReal ((x ^ 6 * B) ^ v) := by
    have h1 : 1 ≤ ENNReal.ofReal (x ^ 6 * B) :=
      ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) hB)
    calc _ ≤ ∏ _j ∈ S, ENNReal.ofReal (x ^ 6 * B) := by
          refine Finset.prod_le_prod fun j _ => ?_
          refine (ctl_moment hx1 (by omega) (by have := hm j; omega)).trans ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
      _ = ENNReal.ofReal (x ^ 6 * B) ^ S.card := Finset.prod_const _
      _ ≤ ENNReal.ofReal (x ^ 6 * B) ^ v := by
          refine pow_le_pow_right₀ h1 ?_
          simpa using Finset.card_le_univ S
      _ = _ := (ENNReal.ofReal_pow (by positivity) _).symm
  calc _ ≤ ENNReal.ofReal Uv * ENNReal.ofReal (flowG L β ^ (-(t : ℤ))) *
        (ENNReal.ofReal (chiReal L β ^ 2 * Q) / susceptibility L β ^ 2) *
          ENNReal.ofReal ((x ^ 6 * B) ^ v) := by
        gcongr
        exact hF
    _ = ENNReal.ofReal (Uv * (flowG L β ^ (-(t : ℤ)) * Q * (x ^ 6 * B) ^ v)) := by
        rw [hdiv, ← ENNReal.ofReal_mul hU, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hU)
        exact ctl_absorb hl hl1 hcg hglo hW.le (by linarith) hp

end Aux5Split
end Z6
