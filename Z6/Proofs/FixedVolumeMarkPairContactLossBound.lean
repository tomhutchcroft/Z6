module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Assembly.ExplorationScore
import Z6.Assembly.MomentGenerator
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.External.MartingaleMoment
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Spatial.ShapeScoreTruncated
import Z6.Spatial.TranscriptScoreMoment

/-!
# Contact losses with fixed volume marks

On the capped set the small-cluster contact moment controls the rate in the exceptional row term.
The first marginal transfers its squared row to the volume-biased law.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977
namespace FixedVolumeMarkPairContactLossBound

open Auxiliary83
open Auxiliary60 (pairEval)

private theorem pair_mono_ae {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F H : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ᵐ ω ∂percolationMeasure L β, ∀ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      F (cluster ω 0) B.1 ≤ H (cluster ω 0) B.1) : pairEval L β F ≤ pairEval L β H :=
  ENNReal.div_le_div_right (contactIntegral_mono hβ (F := F) (H := H) h) _

private theorem pair_add {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F H : Set Site → Set Site → ℝ≥0∞) :
    pairEval L β (fun A B => F A B + H A B) = pairEval L β F + pairEval L β H :=
  (congrArg (· / ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
    (contactIntegral_add hβ F H)).trans ENNReal.add_div

private theorem marginal {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (f : Set Site → ℝ≥0∞) :
    pairEval L β (fun A _ => f A) ≤
      ENNReal.ofReal (flowG L β)⁻¹ * volumeBiased L β f := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hN := (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  unfold pairEval
  rw [(moment_generator hL hβ).2.2.1 f, mul_comm (ENNReal.ofReal _),
    ENNReal.mul_div_cancel_right hN ENNReal.ofReal_ne_top]
  unfold volumeBiased
  rw [← mul_div_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply ENNReal.div_le_div_right
  refine lintegral_mono fun ω => ?_
  rw [mul_left_comm (ENNReal.ofReal (flowG L β)⁻¹)]
  apply mul_le_mul_right
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  by_cases hf : (cluster ω 0).Finite
  · rw [← hf.coe_toFinset, finLift_coe]
    exact Auxiliary49.attachRate_one_le_inv_flowG hL hβ hG _
  · simpa [finLift, hf] using (inv_nonneg.mpr hG.le)

private theorem pair_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ≥0∞) (ha : a ≠ ⊤) (F : Set Site → Set Site → ℝ≥0∞) :
    pairEval L β (fun A B => a * F A B) = a * pairEval L β F :=
  (congrArg (· / ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
    (contactIntegral_mul hβ a ha F)).trans (mul_div_assoc _ _ _)

private noncomputable def score (L : ℕ) (β : ℝ≥0) (R : ℝ) (U : Finset Site)
    (B : Set Site) : ℝ≥0∞ :=
  if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then ENNReal.ofReal (|shapeScore L β U B| ^ 2)
  else 0

private theorem score_estimate :
    ∃ D > (0 : ℝ), ∀ L : ℕ, ∀ β : ℝ≥0, 1 / 2 ≤ (β : ℝ) → ∀ R : ℝ, 0 < R →
      ∀ U : Finset Site, ∀ x : Site, x ∉ U →
        (∫⁻ ω, ((clusterOff U ω x).encard : ℝ≥0∞) * score L β R U (clusterOff U ω x)
          ∂percolationMeasure L β) ≤ ENNReal.ofReal (D * R) * offMoment L β U 1 x := by
  have ht := transcript_score_moment_of_inputs @exploration_score
    (@martingale_moment_inequality.{0})
  obtain ⟨C, hC⟩ := shape_score_truncated_of_inputs ht @exploration_score 1 le_rfl
  refine ⟨(max C 1) * 5, by positivity, ?_⟩
  intro L β hb R hR U x hx
  have hb' : 0 < (β : ℝ) := by linarith
  have hi : ((β : ℝ) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hb')]
    nlinarith [sq_nonneg ((β : ℝ) - 1/2)]
  have h := hC L β hb' U x R hR
  simp only [Real.toNNReal_coe, pow_one, Nat.sub_self, pow_zero, mul_one] at h
  let S := {ω : Config | ((clusterOff U ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}
  have hS : MeasurableSet S := measurableSet_le
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)) measurable_const
  rw [mul_comm (max C 1 * 5), ENNReal.ofReal_mul hR.le, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul (le_max_left C 1) (by linarith : 1 + ((β : ℝ)^2)⁻¹ ≤ 5)
      (by positivity) (by positivity))) _)) _)
  rw [← lintegral_indicator hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ S
  · have hx' : x ∈ clusterOff U ω x := ⟨hx, mem_cluster_self _ _⟩
    rw [Set.indicator_of_mem hω, score, ite_eq_left (show _ ≤ ENNReal.ofReal R from hω),
      shapeScore_eq L β U hx']
    exact mul_le_mul_left hω _
  · simp only [score, ite_eq_right (show ¬_ ≤ ENNReal.ofReal R from hω), mul_zero, zero_le]

private theorem score_split {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : 0 < (β : ℝ)) (R : ℝ) :
    pairEval L β (fun A B => if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
      mergeRate L A B ^ 2 else 0) ≤
      2 * (pairEval L β (fun _ B => score L β R ∅ B) +
        pairEval L β (fun A B => finLift (fun U => score L β R U B) A)) := by
  rw [← pair_add hβ, ← pair_mul hβ _ (by simp)]
  refine pair_mono_ae hβ ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_shape_probability_pos hβ] with ω hfin hpos
  rintro ⟨B, ⟨x, rfl⟩, hne⟩
  dsimp only
  split_ifs with hx
  · let U := (hfin 0).toFinset
    let A := (hfin x).toFinset
    have hU : (U : Set Site) = cluster ω 0 := (hfin 0).coe_toFinset
    have hA : (A : Set Site) = cluster ω x := (hfin x).coe_toFinset
    have hxU : x ∉ U := fun h => hne (cluster_eq_of_mem (hU ▸ (show x ∈ (U : Set Site) from h)))
    have hxA : x ∈ A := by
      change x ∈ (A : Set Site)
      rw [hA]
      exact mem_cluster_self ω x
    have hdis : Disjoint A (∅ ∪ U) := by
      rw [Finset.empty_union]
      exact Finset.disjoint_left.2 fun y hy =>
        Auxiliary45.cluster_disjoint_of_root_cluster_eq ω U hU.symm hxU (hA ▸ (show y ∈ (A : Set Site) from hy))
    have hprob := hpos x
    rw [← hA] at hprob
    have hdiff := (cluster_shape_score_difference hL hb ∅ A U x hxA hdis
      (Finset.disjoint_empty_right U)).2 (by simpa only [clusterOff_empty, Real.toNNReal_coe] using hprob)
    have hd : (mergeRate L A U).toReal = siteScore L β U x A - siteScore L β ∅ x A := by
      simpa only [Finset.empty_union, siteScore] using hdiff.2.2
    have hcut : ((A : Set Site).encard : ℝ≥0∞) ≤ ENNReal.ofReal R := by rwa [hA]
    rw [← hA, ← hU, finLift_coe, score, score, ite_eq_left hcut, ite_eq_left hcut,
      shapeScore_eq L β ∅ hxA, shapeScore_eq L β U hxA, Auxiliary45.mergeRate_symm L U A]
    have hreal : (mergeRate L A U).toReal ^ 2 ≤
        2 * (|siteScore L β ∅ x A| ^ 2 + |siteScore L β U x A| ^ 2) := by
      rw [hd, sq_abs, sq_abs]
      nlinarith only [sq_nonneg (siteScore L β U x A + siteScore L β ∅ x A)]
    have h := ENNReal.ofReal_le_ofReal hreal
    rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_add
      (by positivity) (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L A U).ne] at h
  · exact zero_le

/-- On the capped second cluster, the squared merge rate costs at most a constant times the cap radius
divided by G. The two scores are estimated under the ordinary and exterior cluster laws
respectively. -/
private theorem small_contact :
    ∃ D > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      1 / 2 ≤ (β : ℝ) → 0 < flowG L β → ∀ R : ℝ, 0 < R →
      pairEval L β (fun A B => if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
        mergeRate L A B ^ 2 else 0) ≤ ENNReal.ofReal (D * R * (flowG L β)⁻¹) := by
  obtain ⟨D, hD, hs⟩ := score_estimate
  refine ⟨4 * D, by positivity, ?_⟩
  intro L hL β hβ hb hG R hR
  have hχ := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt := (susceptibility_lt_top hβ).ne
  let f := score L β R ∅
  let H (A B : Set Site) := finLift (fun U => score L β R U B) A
  have hf : volumeBiased L β f ≤ ENNReal.ofReal (D * R) := by
    have h := hs L β hb R hR ∅ 0 (Finset.notMem_empty _)
    simp only [offMoment, pow_one, clusterOff_empty] at h
    exact (ENNReal.div_le_iff hχ hχt).mpr h
  have hn : volumeBiased L β (fun _ => 1) = 1 := by
    simp only [volumeBiased, mul_one]
    exact ENNReal.div_self hχ hχt
  have hbefore : pairEval L β (fun _ B => f B) ≤
      ENNReal.ofReal (flowG L β)⁻¹ * ENNReal.ofReal (D * R) := by
    have hswap := contactIntegral_swap hβ (fun _ B => f B) (by
      intro z A B
      simp only [f, score, (add_left_injective z).encard_image, shapeScore_shift])
    change contactIntegral L β _ / _ ≤ _
    rw [hswap]
    exact (marginal hL hβ hG f).trans (mul_le_mul_right hf _)
  have hafter : pairEval L β H ≤ ENNReal.ofReal (D * R) * ENNReal.ofReal (flowG L β)⁻¹ := by
    have hzero (A B : Set Site) (hB : ¬B.Finite) : H A B = 0 := by
      simp [H, finLift, score, Set.encard_eq_top_iff.mpr hB, ENNReal.ofReal_ne_top]
    have h := contactIntegral_exterior_le hβ H hzero (ENNReal.ofReal (D * R)) (by
      intro U x
      simp only [H, finLift_coe]
      exact hs L β hb R hR U x x.2)
    have hm := marginal hL hβ hG (fun _ => 1)
    rw [hn, mul_one] at hm
    exact (ENNReal.div_le_div_right h _).trans ((mul_div_assoc _ _ _).le.trans
      (mul_le_mul_right hm _))
  refine (score_split hL hβ (by linarith) R).trans ((mul_le_mul_right
    (add_le_add hbefore hafter) _).trans ?_)
  rw [show 4 * D * R * (flowG L β)⁻¹ = 4 * (D * R) * (flowG L β)⁻¹ by ring,
    ENNReal.ofReal_mul (show 0 ≤ 4 * (D * R) by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

private theorem rate_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {G χ ζ d M D b ρ : ℝ} (hG : 0 < G) (hχ : 0 < χ) (hζ : 0 < ζ)
    (hd : 0 < d) (hd1 : d ≤ 1) (hρ : ρ ≤ 1) (hD : 0 < D)
    (hB : Real.sqrt (ζ / χ ^ 2) / G ≤ M) (hGi : G⁻¹ ≤ b * d ^ (-1 : ℝ))
    (hs : ∀ R : ℝ, 0 < R →
      pairEval L β (fun A B => if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
        mergeRate L A B ^ 2 else 0) ≤ ENNReal.ofReal (D * R * G⁻¹)) :
    pairEval L β (fun A B =>
      if (B.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (d ^ (-ρ)) then
        (mergeRate L A B / ENNReal.ofReal (G * χ)) ^ 2 else 0) ≤
      ENNReal.ofReal (D * M ^ 2 * b * d ^ (-2 : ℝ)) := by
  let R := d ^ (-ρ) * ζ
  let q := (G * χ)⁻¹ ^ 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hq : 0 ≤ q := sq_nonneg _
  have hcomp : q * (D * R * G⁻¹) ≤ D * M ^ 2 * b * d ^ (-2 : ℝ) := by
    calc
      _ = D * (Real.sqrt (ζ / χ ^ 2) / G) ^ 2 * G⁻¹ * d ^ (-ρ) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        dsimp [R, q]
        field_simp
      _ ≤ D * M ^ 2 * (b * d ^ (-1 : ℝ)) * d ^ (-1 : ℝ) := by
        have hp : 0 ≤ Real.sqrt (ζ / χ ^ 2) / G := by positivity
        have hi := (inv_pos.mpr hG).trans_le hGi
        have := Real.rpow_le_rpow_of_exponent_ge hd hd1 (neg_le_neg hρ)
        gcongr
      _ = _ := by
        rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hd]
        ring
  let F (A B : Set Site) := if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
    mergeRate L A B ^ 2 else 0
  refine le_trans (b := pairEval L β (fun A B => ENNReal.ofReal q * F A B)) ?_ ?_
  · refine pair_mono_ae hβ (ae_of_all _ fun ω B => ?_)
    dsimp only [F, R, q]
    simp only [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hζ).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
    split_ifs
    · rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.div_eq_inv_mul, mul_pow]
    · rw [mul_zero]
  · rw [pair_mul hβ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hs R hR) _).trans ?_
    rw [← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal hcomp

private theorem stopped_bounds (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (ρ : ℝ) (hρ : ρ ≤ 1) :
    ∃ b > (0 : ℝ), ∃ U > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let G := flowG L β
        1 ≤ L ∧ 0 < d ∧ d ≤ 1 ∧ 0 < G ∧ G⁻¹ ≤ b * d ^ (-1 : ℝ) ∧
        pairEval L β (fun A B =>
          if (B.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) ≤ ENNReal.ofReal (d ^ (-ρ)) then
            (mergeRate L A B / ENNReal.ofReal (G * chiReal L β)) ^ 2 else 0) ≤
          ENNReal.ofReal (U * d ^ (-2 : ℝ)) := by
  obtain ⟨D, hD, hsmall⟩ := small_contact
  obtain ⟨c, hc, Lg, hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀₁
  refine ⟨c⁻¹, by positivity, D * M ^ 2 * c⁻¹ + 1, by positivity, max (max Lg 1) ⌈c₀⁻¹⌉₊, ?_⟩
  intro L hL T H β hβ hs hT d G
  have hL1 : 1 ≤ L := by omega
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hd, hd1⟩ := Auxiliary242.lambda_le_one hL1 (by omega) H hβ hs hT
  obtain ⟨t, ht, htβ, he⟩ := Auxiliary269.exists_entry_time hL1 hβ hs
  let β₀ : ℝ≥0 := ⟨t, by linarith⟩
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal htβ).trans_lt hβ'
  have hG := Auxiliary282.flowG_pos_stopped hL1 H hβ hs hT
  have hGi : G⁻¹ ≤ c⁻¹ * d ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← mul_inv]
    apply (inv_anti₀ (mul_pos hc hd) ·)
    have h1 := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (0.287 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h1
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans
      (hg L (by omega) T H β₀ hβ₀ he β hβ hs hT).2.2
  refine ⟨hL1, hd, hd1, hG, hGi, ?_⟩
  have hb := (Auxiliary269.lambda_le_of_stopped hL1 H hβ hs hT).1
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL1]
  have hB := (H.1.2.2.2 β β.coe_nonneg hβ' hhalf hT).2.2.2.2
  refine (rate_bound hβ hG (chiReal_pos hβ') (zero_lt_one.trans_le (one_le_zetaReal hβ'))
    hd hd1 hρ hD hB hGi (hsmall L hL1 β hβ hb hG)).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg hd.le _))

private theorem young (x y : ℝ≥0∞) {d : ℝ} (hd : 0 < d) :
    x * y ≤ ENNReal.ofReal (d ^ (4 : ℝ)) * x ^ 2 +
      ENNReal.ofReal (d ^ (-4 : ℝ)) * y ^ 2 := by
  let t := ENNReal.ofReal (d ^ (4 : ℝ))
  rw [Real.rpow_neg hd.le, ENNReal.ofReal_inv_of_pos (by positivity)]
  rcases le_total y (t * x) with h | h
  · refine (mul_le_mul_right h x).trans (le_trans ?_ le_self_add)
    change x * (t * x) ≤ t * x ^ 2
    exact le_of_eq (by ring)
  · have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < d ^ (4 : ℝ))).ne'
    have hx : x ≤ t⁻¹ * y := by
      calc
        x = t⁻¹ * (t * x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := mul_le_mul_right h _
    refine (mul_le_mul_left hx y).trans (le_trans ?_ le_add_self)
    rw [mul_assoc, ← sq]

private theorem pair_mono_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F H : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ A B : Finset Site, A.Nonempty → Disjoint A B → F A B ≤ H A B) :
    pairEval L β F ≤ pairEval L β H := by
  refine pair_mono_ae hβ ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  rintro ⟨B, ⟨x, rfl⟩, hne⟩
  let A := (hfin 0).toFinset
  let B := (hfin x).toFinset
  have ha : (A : Set Site) = cluster ω 0 := (hfin 0).coe_toFinset
  have hb : (B : Set Site) = cluster ω x := (hfin x).coe_toFinset
  have hneA : A.Nonempty := by
    rw [← Finset.coe_nonempty, ha]
    exact ⟨0, mem_cluster_self _ _⟩
  have hdis : Disjoint A B := by
    rw [← Finset.disjoint_coe, ha, hb]
    exact Auxiliary282.pair_disjoint ω _ ⟨x, rfl⟩ hne
  have hAB := h A B hneA hdis
  rw [ha, hb] at hAB
  exact hAB

/-- Transfer the pointwise second deletion estimate inside the volume cap.
The rate and the row are separated with reciprocal powers of the coupling. -/
private theorem capped_loss {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {d ρ : ℝ} (hd : 0 < d) (i j : ℕ) (Z : Set Site → ℝ≥0∞)
    (Y F₁ F : Set Site → Set Site → ℝ≥0∞) (tail : Finset Site → ℝ≥0∞)
    (hl : ∀ A B : Finset Site, A.Nonempty → Disjoint A B →
      F A B ≤ ENNReal.ofReal (2 * d ^ (-ρ)) * F₁ A B + tail A) :
    pairEval L β (fun A B =>
      if Z A ≤ ENNReal.ofReal (d ^ (-ρ)) ∧ Z B ≤ ENNReal.ofReal (d ^ (-ρ)) then
        Z A ^ i * Z B ^ j * Y A B * F A B else 0) ≤
      ENNReal.ofReal (d ^ (-ρ * (i + j : ℝ))) *
        (ENNReal.ofReal (2 * d ^ (-ρ)) * pairEval L β (fun A B => Y A B * F₁ A B) +
          (ENNReal.ofReal (d ^ (4 : ℝ)) * pairEval L β (fun A B =>
            if Z B ≤ ENNReal.ofReal (d ^ (-ρ)) then Y A B ^ 2 else 0) +
          ENNReal.ofReal (d ^ (-4 : ℝ)) * pairEval L β (fun A _ =>
            finLift (fun U => tail U ^ 2) A))) := by
  rw [← pair_mul hβ _ ENNReal.ofReal_ne_top, ← pair_mul hβ _ ENNReal.ofReal_ne_top,
    ← pair_mul hβ _ ENNReal.ofReal_ne_top, ← pair_add hβ, ← pair_add hβ,
    ← pair_mul hβ _ ENNReal.ofReal_ne_top]
  refine pair_mono_fin hβ ?_
  intro A B hneA hdis
  rw [finLift_coe]
  by_cases h : Z A ≤ ENNReal.ofReal (d ^ (-ρ)) ∧ Z B ≤ ENNReal.ofReal (d ^ (-ρ))
  · rw [ite_eq_left h, ite_eq_left h.2]
    have hmark : Z A ^ i * Z B ^ j ≤ ENNReal.ofReal (d ^ (-ρ * (i + j : ℝ))) := by
      rw [← Auxiliary282.rpow_aux hd, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
      exact mul_le_mul' (pow_le_pow_left' h.1 _) (pow_le_pow_left' h.2 _)
    rw [mul_assoc (Z _ ^ i * _)]
    refine mul_le_mul' hmark ((mul_le_mul_right (hl A B hneA hdis) _).trans ?_)
    rw [mul_add, mul_left_comm (Y A B)]
    exact add_le_add le_rfl (young _ _ hd)
  · rw [ite_eq_right h]
    exact zero_le

private theorem power_mul {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (b x y : ℝ) :
    ENNReal.ofReal (a * d ^ x) * ENNReal.ofReal (b * d ^ y) =
      ENNReal.ofReal (a * b * d ^ (x + y)) := by
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hd]
  congr 1
  ring

private theorem power_shift {d : ℝ} (hd : 0 < d) (b x y : ℝ) :
    ENNReal.ofReal (d ^ x) * ENNReal.ofReal (b * d ^ y) =
      ENNReal.ofReal (b * d ^ (x + y)) := by
  simpa only [one_mul] using power_mul hd zero_le_one b x y

-- After the marginal costs one inverse power, the row square still has six
-- powers. Both terms in Young's inequality therefore retain two powers.
private theorem powers {d ρ n κ C U b V W : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hκ : κ ≤ 1) (hcost : ρ * (n + 1) ≤ κ / 4) (hρ : 0 < ρ)
    (hC : 0 < C) (hU : 0 < U) (hb : 0 < b) (hV : 0 < V) (hW : 0 < W) :
    ENNReal.ofReal (d ^ (-ρ * n)) *
        (ENNReal.ofReal (2 * d ^ (-ρ)) * ENNReal.ofReal (C * d ^ (1 + κ / 2)) +
          (ENNReal.ofReal (d ^ (4 : ℝ)) * ENNReal.ofReal (U * d ^ (-2 : ℝ)) +
          ENNReal.ofReal (d ^ (-4 : ℝ)) * (ENNReal.ofReal (b * d ^ (-1 : ℝ)) *
            ENNReal.ofReal (V * d ^ (7 : ℝ))))) +
      ENNReal.ofReal (W * d ^ (1 + κ / 4)) ≤
      ENNReal.ofReal ((2 * C + (U + b * V) + W) * d ^ (1 + κ / 4)) := by
  rw [power_mul hd (by norm_num : (0 : ℝ) ≤ 2), power_shift hd U, power_mul hd hb.le,
    power_shift hd (b * V), mul_add, mul_add, power_shift hd (2 * C), power_shift hd U,
    power_shift hd (b * V)]
  have h (a x : ℝ) (ha : 0 ≤ a) (hx : 1 + κ / 4 ≤ x) :
      ENNReal.ofReal (a * d ^ x) ≤ ENNReal.ofReal (a * d ^ (1 + κ / 4)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 hx) ha)
  refine (add_le_add (add_le_add (h (2 * C) _ (by positivity) (by linarith))
    (add_le_add (h U _ hU.le (by linarith)) (h (b * V) _ (by positivity) (by linarith))))
      le_rfl).trans_eq ?_
  simp only [add_mul]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem split_pair {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (p : Set Site → Set Site → Prop) [∀ A B, Decidable (p A B)]
    (F : Set Site → Set Site → ℝ≥0∞) :
    pairEval L β F = pairEval L β (fun A B => if p A B then F A B else 0) +
      pairEval L β (fun A B => if p A B then 0 else F A B) := by
  rw [← pair_add hβ]
  congr 1
  funext A B
  split <;> simp

end FixedVolumeMarkPairContactLossBound
end Auxiliary2977

open Auxiliary2977.FixedVolumeMarkPairContactLossBound

/-- One fixed pair of mark orders suffices, since a fixed finite list takes the maximum of the
resulting constants and thresholds.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem fixed_volume_mark_pair_contact_loss_bound_of_inputs
    (h_unmarked_first_pair_contact_loss_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let D₁ := finLift (attachRate L β 1)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let cs := (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (D₁ A))) ^ (1 / 2 : ℝ) *
            (E (fun A C => loss 1 A C ^ 2 / ENNReal.ofReal (D₁ A))) ^ (1 / 2 : ℝ)
          E (fun A C => Y A C * loss 1 A C) ≤ cs ∧
          cs ≤ ENNReal.ofReal (C * lam ^ (1 + κ / 2)))
    (h_truncate_pair_contact_loss_volume_marks : ∀ (i j : ℕ) (ρ P : ℝ) (_hρ : 0 < ρ) (_hP : 0 < P)
    (_hcost : ρ * (i + j : ℝ) < ((1 / 250 : ℝ) / 8) / 8)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),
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
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
            let good := fun A B => Z A ≤ ENNReal.ofReal (lam ^ (-ρ)) ∧
              Z B ≤ ENNReal.ofReal (lam ^ (-ρ))
            let F := fun A B => mark i j A B * Y A B * loss m A B
            E (fun A B => if good A B then F A B else 0) ≤
              ENNReal.ofReal (lam ^ (-ρ * (i + j : ℝ))) * E (fun A B => Y A B * loss m A B) ∧
            E (fun A B => if good A B then 0 else F A B) ≤ ENNReal.ofReal (C * lam ^ P))
    (h_pair_second_deletion_volume_truncation : ∀ (ρ P : ℝ) (_hρ : 0 < ρ) (_hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let tail (A : Finset Site) := R A (fun C =>
            if ENNReal.ofReal (lam ^ (-ρ)) < Z C then Z C else 0)
          (∀ A B : Finset Site, A.Nonempty → Disjoint A B →
            loss 2 A B ≤ ENNReal.ofReal (2 * lam ^ (-ρ)) * loss 1 A B + tail A) ∧
          volumeBiased L β (finLift (fun A => tail A ^ 2)) ≤ ENNReal.ofReal (C * lam ^ P))
    (i j : ℕ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
            E (fun A C => mark i j A C * Y A C * loss m A C) ≤
                  ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  let k : ℝ := (1 / 250 : ℝ) / 8
  let n : ℝ := (i : ℝ) + j
  -- Reserve one extra factor for the reduction of the second deletion.
  let ρ := k / 8 / (n + 1)
  have hk : 0 < k := by norm_num [k]
  have hk1 : k ≤ 1 := by norm_num [k]
  have hn : 0 ≤ n := by unfold n; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have he : ρ * (n + 1) = k / 8 := div_mul_cancel₀ _ (by positivity)
  have hcost : ρ * n < k / 8 := by linarith
  have hr : ρ ≤ 1 := by nlinarith [mul_nonneg hρ.le hn]
  obtain ⟨C, hC, Lc, hfirst⟩ :=
    h_unmarked_first_pair_contact_loss_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨W, hW, Lw, hmarks⟩ := h_truncate_pair_contact_loss_volume_marks i j ρ
    (1 + k / 4) hρ (by positivity) hcost δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨b, hb, U, hU, Lu, hbounds⟩ := stopped_bounds δ M c₀ K K' hc₀ hc₀₁ ρ hr
  obtain ⟨τe₀, hτ, hsecond⟩ := h_pair_second_deletion_volume_truncation ρ 7 hρ
    (by norm_num) Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨V, hV, Lv, hsecond'⟩ := hsecond τe hτe hτe' Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨2 * C + (U + b * V) + W, by positivity, max (max Lc Lw) (max Lv Lu), ?_⟩
  intro L hL T HS β hβ hs hT Site G χ ζ lam E Y Z ell loss mark κ ca m hm
  have H := HS.1
  obtain ⟨hL1, hd, hd1, hG, hGi, hrate⟩ := hbounds L (by omega) T H β hβ hs hT
  have h₁ := hfirst L (by omega) T H β hβ hs hT
  have hbase : E (fun A B => Y A B * loss 1 A B) ≤ ENNReal.ofReal (C * lam ^ (1 + k / 2)) :=
    h₁.1.trans h₁.2
  let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
    (∫⁻ ω, ∑' B : clustersOff A ω, ((B : Set Site).encard : ℝ≥0∞) *
      mergeRate L A B * f B ∂percolationMeasure L β) / ENNReal.ofReal (G * χ * A.card)
  let tail (A : Finset Site) := R A (fun B =>
    if ENNReal.ofReal (lam ^ (-ρ)) < Z B then Z B else 0)
  obtain ⟨h₂, ht⟩ := hsecond' L (by omega) T HS β hβ hs hT
  have hl : ∀ A B : Finset Site, A.Nonempty → Disjoint A B →
      loss m A B ≤ ENNReal.ofReal (2 * lam ^ (-ρ)) * loss 1 A B + tail A := by
    rcases hm with rfl | rfl
    · intro A B _ _
      have ht' : 1 ≤ lam ^ (-ρ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr hρ.le)
      have ht'' : 1 ≤ ENNReal.ofReal (2 * lam ^ (-ρ)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (le_mul_of_one_le_left' ht'').trans le_self_add
    · exact h₂
  have hrow := (marginal hL1 hβ hG (finLift fun A => tail A ^ 2)).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hGi) ht)
  let good := fun A B => Z A ≤ ENNReal.ofReal (lam ^ (-ρ)) ∧ Z B ≤ ENNReal.ofReal (lam ^ (-ρ))
  let F := fun A B => mark i j A B * Y A B * loss m A B
  have hbad := (hmarks L (by omega) T H β hβ hs hT m hm).2
  have hgood := capped_loss hβ hd i j Z Y (loss 1) (loss m) tail (ρ := ρ) hl
  refine (split_pair hβ good F).trans_le ((add_le_add hgood hbad).trans ?_)
  refine le_trans ?_ (powers hd hd1 hk1 (n := n) (ρ := ρ) (by linarith) hρ hC hU hb hV hW)
  exact add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_right hbase _)
    (add_le_add (mul_le_mul_right hrate _) (mul_le_mul_right hrow _))) _) le_rfl

end Z6
