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
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Assembly.ChiBijection
import Z6.Assembly.MomentGenerator
import Z6.Assembly.GhostPivotalFactorialRecursion
import Z6.Assembly.ExplorationScore
import Z6.Assembly.TranscriptScoreMoment
import Z6.Assembly.ShapeScoreTruncated
import Z6.Spatial.ShapeScoreUntruncated
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.ShellSeedGrowthLowerBoundAux
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Proofs.SmallSeedBiasedComparison
import Z6.Proofs.SmallSeedStoppedLikelihoodBound
import Z6.Proofs.SmallSeedTiltedQueryBounds
import Z6.Proofs.GhostHittingFreeBoxLimit
import Z6.Proofs.GhostHittingScoreDerivativeBound
import Z6.Proofs.GhostHittingIntensityComparison
import Z6.Proofs.LargeRatePartOfAttachmentShell
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PairNormalizedContactMomentAux

/-!
# Genuine graph truncation via the score and the growth of a seed

The auxiliary module assigns each bad tuple to an edge attaining its largest score. After
rerooting there and summing over the other vertices, the remaining expression is a weighted pair
tail. Here we bound that tail with arbitrarily high moments. Throughout, x is the large cutoff
λ^(-γ). The pair measure omits the normalizing factor Gχ², so the estimates keep track of the
extra power of G explicitly.
-/
public section
open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1205
noncomputable section
open Auxiliary93 (edge rootProb rootedMass shapeProb)
variable {L : ℕ} {β : ℝ≥0}

private theorem transfer (M : ℝ) :
    ∃ C : ℝ, ∀ (L : ℕ), 1 ≤ L → ∀ (y b : ℝ≥0) (R : ℝ),
      1 / 2 ≤ (y : ℝ) → y < b → (b : ℝ) ≤ 2 → 0 ≤ R →
      ((b : ℝ) - y) * Real.sqrt R ≤ M → (b : ℝ≥0∞) < criticalIntensity L →
      ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
      volumeBiased L b (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L y / susceptibility L b) *
          volumeBiased L y f ^ (1 - 1 / (2:ℝ)) := by
  have der := @ghost_hitting_score_derivative_bound_of_inputs @exploration_score @ghost_pivotal_factorial_recursion
  exact small_seed_biased_comparison_of_inputs (@small_seed_stopped_likelihood_bound_of_inputs
    small_seed_tilted_query_bounds (@ghost_hitting_intensity_comparison_of_inputs @der
      (@ghost_hitting_free_box_limit_of_inputs @der))) 2 M (by norm_num)

private theorem raw_score (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (β : ℝ≥0), 1/2 ≤ (β : ℝ) → ∀ (U : Shape) (u : Site), u ∉ U →
    ∑' A : Shape, shapeProb L β U A * (if u ∈ A then
      (A.card : ℝ≥0∞) * ENNReal.ofReal (|Auxiliary83.shapeScore L β U A| ^ (2*j)) else 0) ≤
        ENNReal.ofReal C * volumeMoment L β (j+1) := by
  obtain ⟨C,hC⟩ := shape_score_untruncated_of_inputs transcript_score_moment shape_score_truncated (j+1) (by omega)
  refine ⟨1 + max C 0 * 5^(j+1), by positivity, fun L β hb U u hu => ?_⟩
  have h := hC L β (by linarith) U u
  rw [Real.toNNReal_coe] at h
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  have hc := Auxiliary49.offMoment_le_volumeMoment L β U (j+1) u hu
  have h' : ENNReal.ofReal (C * (1 + ((β:ℝ)^2)⁻¹) ^ (j+1)) ≤
      ENNReal.ofReal (max C 0 * 5^(j+1)) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (Auxiliary84.beta_factor_le hb) _) (by positivity) (by positivity)
  refine le_trans ?_ (add_le_add hc (h.trans (mul_le_mul' h' hc)))
  rw [← Auxiliary93.shape_lintegral, offMoment, ← lintegral_add_left (by exact (Auxiliary49.measurable_off_cluster_card U ⟨u, hu⟩).pow_const _)]
  refine lintegral_mono fun ω => ?_
  by_cases hx : ∃ A : Shape, clusterOff U ω u = A
  · obtain ⟨A,hA⟩ := hx
    rw [tsum_eq_single A]
    · have ha : u ∈ A := Finset.mem_coe.mp (hA ▸ (show u ∈ clusterOff U ω u by
        rw [clusterOff_of_notMem hu]; exact mem_cluster_self _ _))
      rw [ite_eq_left ((Auxiliary93.mem_shape_event ha).mpr hA), ite_eq_left ha, hA,
        Auxiliary83.shapeScore_eq L β U (Finset.mem_coe.mpr ha), Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      let t := |Auxiliary83.siteScore L β U u A|
      change _ * ENNReal.ofReal (t ^ (2*j)) ≤ _ + ENNReal.ofReal (t ^ (2*(j+1)))
      have ht : 0 ≤ t := abs_nonneg _
      rw [pow_mul, pow_mul, ENNReal.ofReal_pow (sq_nonneg _), ENNReal.ofReal_pow (sq_nonneg _), pow_succ, pow_succ]
      rcases le_total (A.card : ℝ≥0∞) (ENNReal.ofReal (t^2)) with hle|hle
      · rw [mul_comm]; exact le_add_left (mul_le_mul_right hle _)
      · rw [mul_comm]; exact le_add_right (mul_le_mul_left (pow_le_pow_left' hle _) _)
    intro B hB
    split_ifs with hb' hm
    · exact (hB (Finset.coe_injective (((Auxiliary93.mem_shape_event hm).mp hb').symm.trans hA))).elim
    all_goals rfl
  · rw [tsum_eq_zero_iff.mpr (fun A => by
      split_ifs with ha hm
      · exact (hx ⟨A,(Auxiliary93.mem_shape_event hm).mp ha⟩).elim
      all_goals rfl)]
    exact zero_le

-- The difference of the two shape scores, with and without deletion of A,
-- gives the contact rate. Bound each score under its corresponding exterior law.
private theorem pair_score (j : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L : ℕ}, 1 ≤ L → ∀ {β : ℝ≥0}, 1/2 ≤ (β : ℝ) →
    (β : ℝ≥0∞) < criticalIntensity L →
    pair L β (fun A C => mergeRate L A C ^ (2*j)) ≤
      ENNReal.ofReal K * susceptibility L β * volumeMoment L β (j+1) := by
  obtain ⟨K,hK,hs⟩ := raw_score j hj
  refine ⟨2^(2*j)*(K+K), by positivity, fun {L} hL {β} hb hb' => ?_⟩
  let S (A C : Shape) := ENNReal.ofReal (|Auxiliary83.shapeScore L β A C| ^ (2*j))
  let V := ENNReal.ofReal K * volumeMoment L β (j+1)
  have hp : avg L β (S ∅) ≤ V := by
    refine le_trans (le_of_eq (tsum_congr fun A => ?_)) (hs L β hb ∅ 0 (by simp))
    unfold rootedMass rootProb; rw [Auxiliary93.rootProb_eq]; unfold S
    split <;> simp [mul_assoc]
  have h1 := (second hL β (S ∅) (by intros; simp only [S, Finset.coe_image,Auxiliary83.shapeScore_shift])).trans (mul_le_mul_right hp _)
  have h2 : pair L β S ≤ susceptibility L β * V := by
    rw [← Auxiliary93.root_mass_total hb', ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    rw [rootedMass, mul_assoc]; apply mul_le_mul_right
    rw [← Auxiliary243.weight_sum hL A, ← ENNReal.tsum_mul_right]
    have hm (C : Shape) := (Auxiliary49.mergeRate_finite_left L A C).trans (tsum_subtype (C : Set Site) (fun y => ENNReal.ofReal (attachWeight L A y)))
    simp only [edge, hm, Set.indicator_apply,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ A
    · refine le_trans (le_of_eq (tsum_eq_zero_iff.mpr fun C => ?_)) zero_le
      by_cases h : y ∈ C
      · rw [Auxiliary93.shapeProb_eq_zero (fun hd => Finset.disjoint_left.mp hd h hy), zero_mul,zero_mul]
      · simp [h]
    refine le_trans ?_ (mul_le_mul_right (hs L β hb A y hy) _)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun C => ?_
    by_cases h : y ∈ C <;> simp [h,S]; exact le_of_eq (by ac_rfl)
  have hpw (A C : Shape) : edge L β A C * mergeRate L A C ^ (2*j) ≤
      (2:ℝ≥0∞)^(2*j) * (edge L β A C * S ∅ C + edge L β A C * S A C) := by
    by_cases hn : shapeProb L β A C = 0
    · simp [edge,hn]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr (show C ≠ ∅ by rintro rfl; simp at hn)
    have hd : Disjoint C A := by by_contra h; exact hn (Auxiliary93.shapeProb_eq_zero h)
    have h0 : 0 < shapeProb L β ∅ C := by
      rw [Auxiliary93.shapeProb_delete hL β hd]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hn
    have h := (cluster_shape_score_difference hL (β := (β:ℝ)) (by linarith) ∅ C A u hu
      (by simpa) (by simp)).2 (by
        simpa only [shapeProb,Real.toNNReal_coe,Auxiliary93.mem_shape_event hu] using
          ENNReal.toReal_pos h0.ne' (measure_ne_top _ _))
    rw [Finset.empty_union, Auxiliary45.mergeRate_symm] at h
    rw [← mul_add, mul_left_comm]; apply mul_le_mul_right
    let b := Auxiliary83.shapeScore L β A C
    let c := Auxiliary83.shapeScore L β ∅ C
    have he : (mergeRate L A C).toReal = b-c := by
      unfold b c; rw [Auxiliary83.shapeScore_eq L β A (Finset.mem_coe.mpr hu), Auxiliary83.shapeScore_eq L β ∅ (Finset.mem_coe.mpr hu)]; exact h.2.2
    have hm : mergeRate L A C ≤ 2 * max (ENNReal.ofReal |c|) (ENNReal.ofReal |b|) := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C)), he,
        ← ENNReal.ofReal_max, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self b, neg_le_abs c, le_max_left |c| |b|, le_max_right |c| |b|])
    refine (pow_le_pow_left' hm (2*j)).trans ?_
    rw [mul_pow]; apply mul_le_mul_right
    unfold S
    rw [ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _)]
    rcases max_choice (ENNReal.ofReal |c|) (ENNReal.ofReal |b|) with h|h <;> rw [h]
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl
  refine le_trans (b := (2:ℝ≥0∞)^(2*j) * (pair L β (fun _ C => S ∅ C) + pair L β S)) ?_
    ((mul_le_mul_right (add_le_add h1 h2) _).trans_eq ?_)
  · unfold pair; simp only [← tsum_add, ← ENNReal.tsum_mul_left, ← mul_add]
    refine tsum_le_tsum fun A => ?_
    refine tsum_le_tsum fun C => ?_
    rw [mul_left_comm ((2:ℝ≥0∞)^(2*j)), mul_add (edge L β A C)]
    exact mul_le_mul_right (hpw A C) _
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add hK.le hK.le]; unfold V; ring

private theorem avg_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞) :
    avg L β (fun A => f A) = susceptibility L β * volumeBiased L β f := by
  rw [volumeBiased, Auxiliary93.root_mass_lintegral hb, ENNReal.mul_div_cancel
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hb).ne]; rfl

private def seed (L : ℕ) (y β : ℝ≥0) (m : ℕ) (A : Shape) :=
  ∫⁻ q, (((Auxiliary52.later A q).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ m ∂Auxiliary52.seedLaw L y β
private def big (L : ℕ) (y β : ℝ≥0) (x : ℝ) (m : ℕ) (A : Shape) : ℝ≥0∞ :=
  if Z L β A ≤ x ∧ ENNReal.ofReal (x/8) ≤ seed L y β m A then 1 else 0

private theorem seed_est (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ} {β y : ℝ≥0}, 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
    1/2 ≤ (y:ℝ) → y < β → (β:ℝ) ≤ 2 → ∀ {x : ℝ}, 0 < x →
    ((β:ℝ)-y)*Real.sqrt (x*zetaReal L β) ≤ M →
    ∀ (j m : ℕ), 1 ≤ j → 1 ≤ m → (∀ A : Shape, A.Nonempty → seed L y β m A < ⊤) →
    ∀ {B : ℝ}, 0 < B →
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (m * (2*j))) ≤ ENNReal.ofReal B →
    ENNReal.ofReal (x^j) * avg L β (big L y β x m) ≤
      susceptibility L β * ENNReal.ofReal (C * (1 + (8^j)^2 * B)) := by
  obtain ⟨C,hC⟩ := transfer M
  refine ⟨max C 1, by positivity, ?_⟩
  intro L β y hL hb hy hyb hb2 x hx hgap j m hj hm hf B hB hv
  have hb' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  let g (A : Set Site) : ℝ≥0∞ := if ENNReal.ofReal (x/8) ≤ finLift (seed L y β m) A then 1 else 0
  let a := susceptibility L β
  let b := susceptibility L y
  have ha := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hat := (susceptibility_lt_top hb).ne
  have hb0 := (zero_lt_one.trans_le (one_le_susceptibility L y)).ne'
  have hbt := (susceptibility_mono L hyb.le).trans_lt (susceptibility_lt_top hb)
  have hr : b/a ≤ 1 := (ENNReal.div_le_iff ha hat).mpr (by rw [one_mul]; exact susceptibility_mono L hyb.le)
  have h := hC L hL y β _ hy hyb hb2 (by positivity) hgap hb g (fun A => by unfold g; split <;> simp)
  have he : avg L β (big L y β x m) ≤ a * (ENNReal.ofReal C * (b/a) * volumeBiased L y g ^ (1 - 1/(2:ℝ))) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← avg_eq hb]; refine tsum_congr fun A => ?_
    simp only [big, Z, g, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      div_le_iff₀ hz, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (mul_pos hx hz).le, ite_and]
  have hF := Auxiliary297.volumeBiased_F_pow_le L hyb.le hb hm (show 1 ≤ 2*j by omega) hz
    (seed L y β m) (fun _ => rfl) hf
  have hmom : ENNReal.ofReal (x^j)^2 * volumeBiased L y g ≤
      ENNReal.ofReal ((8^j:ℝ)^2) * (a/b * ENNReal.ofReal B) := by
    refine le_trans ?_ (mul_le_mul_right (hF.trans (mul_le_mul_right hv _)) _)
    simp only [volumeBiased, ← mul_div_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ x^j)]
    apply ENNReal.div_le_div_right
    refine lintegral_mono fun ω => ?_
    rw [mul_left_comm, mul_left_comm (ENNReal.ofReal ((8^j:ℝ)^2))]
    apply mul_le_mul_right; unfold g; split
    · next hg =>
      rw [mul_one, mul_comm 2 j]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (pow_le_pow_left' hg (j*2)) _)
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← pow_mul, ← pow_mul, ← mul_pow]
      congr 2; field_simp
    · simp
  let t := ENNReal.ofReal (x^j) * volumeBiased L y g ^ (1 - 1/(2:ℝ))
  have ht : b/a * t ≤ 1 + ENNReal.ofReal ((8^j:ℝ)^2) * ENNReal.ofReal B := by
    have ht' : t ≤ 1 + t^2 := by simpa using Auxiliary1007.mul_le_add_sq 1 t
    refine (mul_le_mul_right ht' _).trans ?_
    rw [mul_add, mul_one]; refine add_le_add hr ?_
    unfold t; rw [mul_pow, ← ENNReal.rpow_mul_natCast, show (1-1/(2:ℝ))*(↑(2:ℕ)) = 1 by norm_num, ENNReal.rpow_one]
    refine (mul_le_mul_right hmom _).trans_eq ?_
    rw [mul_left_comm, ← mul_assoc (b/a), ENNReal.div_mul_div_cancel ha hat, ENNReal.div_self hb0 hbt.ne, one_mul]
  refine (mul_le_mul_right he _).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 1)) ht) _)
  unfold t a; ac_rfl

private theorem row_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Shape) (f : Set Site → ℝ≥0∞) :
    (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f C ∂percolationMeasure L β) =
      ∑' C : Shape, edge L β A C * f C := by
  let F (C : Set Site) := (C.encard : ℝ≥0∞) * mergeRate L A C * f C
  let F₀ (C : Set Site) := if C.Finite then F C else 0
  refine Eq.trans (b := ∫⁻ ω, ∑' C : clustersOff A ω, F₀ C.val ∂percolationMeasure L β) ?_ ?_
  · refine lintegral_congr_ae ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    refine tsum_congr fun ⟨C,x,hx,he⟩ => ?_
    exact (ite_eq_left (show C.Finite by rw [he]; exact (hω x).subset (Auxiliary1007.cluster_closeAt_subset A ω x))).symm
  simp_rw [Auxiliary45.tsum_clustersOff_eq_finset A _ F₀ (fun B hB => ite_eq_right hB)]
  simpa only [Set.indicator_apply,F₀,F,Finset.finite_toSet,ite_true,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,edge,mul_assoc]
    using Auxiliary93.shape_lintegral L β A (fun C => C.card * mergeRate L A C * f C)

private theorem row_full (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β)
    (A : Shape) (ha : A.Nonempty) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (∑' C : Shape, edge L β A C * (ENNReal.ofReal (Z L β C)) ^ (m-1)) =
      ENNReal.ofReal (flowG L β * chiReal L β * A.card * attachRate L β m A) := by
  have hh : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hh
  have hz := zero_lt_one.trans_le (one_le_zetaReal hh)
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have ht := (Auxiliary49.attachMoment_le hL β A m).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (volumeMoment_lt_top hb m))
  have he : flowG L β * chiReal L β * A.card * attachRate L β m A =
      (attachMoment L β A m).toReal / zetaReal L β ^ (m-1) := by
    unfold attachRate
    rcases hm with rfl|rfl
    · rw [volumeMoment_one, ← chiReal_coe, Nat.sub_self, pow_zero]; field_simp
    · rw [volumeMoment_two, volumeSecondMoment_toReal_eq hb, show 2-1 = 1 by rfl, pow_one]; field_simp
  rw [he, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal ht.ne, ENNReal.ofReal_pow hz.le, div_eq_mul_inv]
  have he' := row_eq hb A (fun C => (C.encard : ℝ≥0∞)^(m-1))
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at he'
  simp only [Z, ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_natCast]
  simp only [div_eq_mul_inv, mul_pow,
    ← ENNReal.inv_pow, ← mul_assoc, ENNReal.tsum_mul_right]
  rw [← he']
  congr 1
  rcases hm with rfl|rfl
  · simpa using Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L β A
  · simp only [Nat.reduceSub,pow_one,mul_right_comm _ (mergeRate _ _ _), ← sq]
    exact Auxiliary49.lintegral_pair_sum_off_eq_attachMoment L β A

-- On the volume cutoff, a large attachment rate forces either a large seed
-- moment or a large contribution from contacts with Y > x.
private theorem heavy_row (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) {y : ℝ≥0} (hy : y ≤ β) {x : ℝ} (hx : 2 ≤ x)
    (hd : (β:ℝ)-y = x⁻¹ / (flowG L β * chiReal L β))
    (j : ℕ) (hj : 1 ≤ j) (A : Shape) (ha : A.Nonempty) (hzA : x⁻¹ ≤ Z L β A)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (hD : x^3 < attachRate L β m A)
    (hn : seed L y β m A < ENNReal.ofReal (x/8)) :
    ENNReal.ofReal (flowG L β * chiReal L β * A.card) * ENNReal.ofReal (x^j) ≤
      ∑' C, edge L β A C * U L β j A C := by
  have hh : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hh
  have hz := zero_lt_one.trans_le (one_le_zetaReal hh)
  have hx0 : 0 < x := by linarith
  have hgc := mul_pos hg hc
  let p := flowG L β * chiReal L β * A.card
  have hp : 0 < p := mul_pos hgc (by exact_mod_cast ha.card_pos)
  have hlow := (Auxiliary1007.F_bounds L hb hy m hm _ _ _ x x⁻¹ _ hz hgc hd.symm (by positivity)
    (by field_simp; linarith) hx0.le (by field_simp; exact le_rfl) A ha).2
  rw [row_eq hb A (fun C => if mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) ≤ ENNReal.ofReal x then ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (m-1) else 0)] at hlow
  let F (C : Shape) := ENNReal.ofReal (Z L β C)^(m-1)
  let lo (C : Shape) := if Y L β A C ≤ x then F C else 0
  have hy' (C : Shape) : ENNReal.ofReal (Y L β A C) = mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) := by
    rw [Y,ENNReal.ofReal_div_of_pos hgc,ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))]
  have hz' (C : Shape) : ((C:Set Site).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) = ENNReal.ofReal (Z L β C) := by
    simp [Z,ENNReal.ofReal_div_of_pos hz]
  simp only [← hy', hz', ENNReal.ofReal_le_ofReal_iff hx0.le] at hlow
  have hsmall : (∑' C, edge L β A C * lo C) ≤ ENNReal.ofReal (p * (x^3 / 2)) := by
    have hl : ENNReal.ofReal (x⁻¹/4*x⁻¹) * ((∑' C, edge L β A C * lo C) / ENNReal.ofReal p) ≤ ENNReal.ofReal (x/8) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hzA) _) _).trans (hlow.trans hn.le)
    rw [← mul_div_assoc, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top] at hl
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (show 0 < x⁻¹/4*x⁻¹ by positivity)).ne' ENNReal.ofReal_ne_top).mp
    refine hl.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
  have he : ENNReal.ofReal (p * (x^3 / 2)) + ENNReal.ofReal p ≤ ∑' C, edge L β A C * F C := by
    rw [← ENNReal.ofReal_add (by positivity) hp.le, show (∑' C, edge L β A C * F C) = _ from row_full hL hb hg A ha m hm]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ p * _
    rw [show p * (x^3 / 2) + p = p * (x^3 / 2 + 1) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_left₀ (by norm_num) hx 3]) hp.le
  have hh' : ENNReal.ofReal p ≤ ∑' C, edge L β A C * (if x < Y L β A C then F C else 0) := by
    refine (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp (he.trans ?_)
    refine le_trans ?_ (add_le_add_left hsmall _)
    rw [← tsum_add]; refine tsum_le_tsum fun C => ?_
    by_cases h : Y L β A C ≤ x <;> simp [lo,h,not_lt.mpr,lt_of_not_ge]
  refine (mul_le_mul_left hh' _).trans ?_
  rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun C => ?_
  rw [mul_assoc]; apply mul_le_mul_right
  split
  · next h =>
    have hz0 : 0 ≤ Z L β C := by unfold Z; positivity
    rw [mul_comm, show F C = _ from (ENNReal.ofReal_pow hz0 (m-1)).symm, ← ENNReal.ofReal_mul (by positivity)]
    unfold U; rw [← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_pow (hx0.trans h).le,
      ← ENNReal.ofReal_add (pow_nonneg (hx0.trans h).le _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (high j hj (by linarith) hz0 h hm)
  · simp

private theorem exc_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) {y : ℝ≥0} (hy : y ≤ β) {x : ℝ} (hx : 2 ≤ x)
    (hd : (β:ℝ)-y = x⁻¹ / (flowG L β * chiReal L β)) (j : ℕ) (hj : 1 ≤ j) :
    ENNReal.ofReal (flowG L β * chiReal L β) * avg L β (exc L β x j) ≤
    ENNReal.ofReal (flowG L β * chiReal L β) * (avg L β (fun A => ENNReal.ofReal (Z L β A) ^ (2*j)) +
      ENNReal.ofReal (x^j) * (avg L β (big L y β x 1) + avg L β (big L y β x 2))) + pair L β (U L β j) := by
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hx0 : 1 ≤ x := by linarith
  unfold avg pair; simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  by_cases h : D L β x A
  · rw [exc,ite_eq_left h]
    by_cases hz : x < Z L β A
    · refine le_add_right (mul_le_mul_right (le_add_right (mul_le_mul_right ?_ _)) _)
      rw [ENNReal.ofReal_pow (by positivity)]
      exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hz.le) _).trans
        (pow_le_pow_right' (by simpa using hx0.trans hz.le) (by omega))
    obtain ⟨m,hm,hD⟩ : ∃ m, (m=1 ∨ m=2) ∧ x^3 < attachRate L β m A := by
      rcases lt_max_iff.mp h.2 with he | he
      · exact ⟨1,.inl rfl,he⟩
      · exact ⟨2,.inr rfl,he⟩
    by_cases hf : ENNReal.ofReal (x/8) ≤ seed L y β m A
    · have he : big L y β x m A = 1 := ite_eq_left ⟨le_of_not_gt hz,hf⟩
      refine le_add_right (mul_le_mul_right (le_add_left ?_) _)
      rw [mul_comm (rootedMass _ _ _)]
      apply mul_le_mul_right
      rcases hm with rfl|rfl <;> simp [he]
    by_cases ha : A.Nonempty
    · rw [ENNReal.tsum_mul_left]
      refine le_add_left (le_trans (le_of_eq ?_)
        (mul_le_mul_right (heavy_row hL hb hg hy hx hd j hj A ha h.1 m hm hD (lt_of_not_ge hf)) (rootProb L β A)))
      rw [ENNReal.ofReal_mul (mul_pos hg hc).le, ENNReal.ofReal_natCast,rootedMass]; ac_rfl
    · simp [rootedMass,Finset.not_nonempty_iff_eq_empty.mp ha]
  · simp [exc,h]

private theorem avg_vol (hb : (β : ℝ≥0∞) < criticalIntensity L) {B : ℝ} {n : ℕ}
    (hv : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^n) ≤ ENNReal.ofReal B) :
    avg L β (fun A => ENNReal.ofReal (Z L β A)^n) ≤ susceptibility L β * ENNReal.ofReal B := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hv _)
  rw [← avg_eq hb]; simp only [normalized_finset,Z]
private theorem rate_moment (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) {M K B : ℝ} (hM : 0 < M) (hK : 0 < K) (hB : 0 < B)
    (hscale : zetaReal L β ≤ (M * (flowG L β * chiReal L β))^2)
    (j : ℕ) (hs : pair L β (fun A C => mergeRate L A C ^ (2*j)) ≤
      ENNReal.ofReal K * susceptibility L β * volumeMoment L β (j+1))
    (hv : (volumeMoment L β (j+1)).toReal / (chiReal L β * zetaReal L β ^ j) ≤ B) :
    pair L β (fun A C => ENNReal.ofReal (Y L β A C)^(2*j)) ≤
      susceptibility L β ^ 2 * ENNReal.ofReal (K*B*M^(2*j)) := by
  have hh : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hh
  have hz := zero_lt_one.trans_le (one_le_zetaReal hh)
  have hχ : ENNReal.ofReal (chiReal L β) = susceptibility L β := by rw [chiReal_coe,ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have he (A C : Shape) : ENNReal.ofReal (Y L β A C) = mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) := by
    rw [Y,ENNReal.ofReal_div_of_pos (mul_pos hg hc),ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))]
  unfold pair; simp only [he,div_eq_mul_inv,mul_pow,← mul_assoc,ENNReal.tsum_mul_right,← ENNReal.inv_pow]
  rw [← div_eq_mul_inv, ENNReal.div_le_iff (by positivity) (by finiteness)]
  refine hs.trans ?_
  rw [← hχ, ← ENNReal.ofReal_toReal (volumeMoment_lt_top hb (j+1)).ne,
    ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow hc.le, ← ENNReal.ofReal_pow (mul_pos hg hc).le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (((div_le_iff₀ (by positivity)).mp hv).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hscale j) hc.le) hB.le))
    (mul_pos hK hc).le).trans_eq ?_
  rw [← pow_mul,mul_pow]; ring

private theorem pair_add (L : ℕ) (β : ℝ≥0) (f g : Shape → Shape → ℝ≥0∞) :
    pair L β (fun A C => f A C + g A C) = pair L β f + pair L β g := by
  simp only [pair,mul_add,tsum_add]

private theorem tail_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hg1 : flowG L β ≤ 1) {y : ℝ≥0} (hy : y ≤ β) {x : ℝ} (hx : 2 ≤ x)
    (hd : (β:ℝ)-y = x⁻¹ / (flowG L β * chiReal L β)) {p n j : ℕ} (hj : 1 ≤ j) (he : p+n = j)
    {B R S : ℝ} (hB : 0 < B) (hR : 0 < R) (hS : 0 < S)
    (hv : avg L β (fun A => ENNReal.ofReal (Z L β A)^(2*j)) ≤ susceptibility L β * ENNReal.ofReal B)
    (hr : pair L β (fun A C => ENNReal.ofReal (Y L β A C)^(2*j)) ≤ susceptibility L β ^ 2 * ENNReal.ofReal R)
    (hs : ∀ m, m=1 ∨ m=2 → ENNReal.ofReal (x^j) * avg L β (big L y β x m) ≤ susceptibility L β * ENNReal.ofReal S) :
    pair L β (tail L β x n) ≤ ENNReal.ofReal (chiReal L β ^ 2 * ((B+(R+B)+2*(B+(S+S)+(R+B))) /
      (flowG L β * x^p))) := by
  let c := susceptibility L β
  let V (A) := ENNReal.ofReal (Z L β A)^(2*j)
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hχ : ENNReal.ofReal (chiReal L β) = c := by rw [chiReal_coe,ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have h1 : ENNReal.ofReal (flowG L β) ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hg1
  have hU : pair L β (U L β j) ≤ c^2 * (ENNReal.ofReal R + ENNReal.ofReal B) := by
    unfold U; rw [pair_add,mul_add]
    refine add_le_add hr ((second hL β V (by intros; simp only [V,Z,Finset.card_image_of_injective _ (add_left_injective _)])).trans ?_)
    rw [sq,mul_assoc]; exact mul_le_mul_right hv _
  have de := exc_bound hL hb hg hy hx hd j hj
  rw [ENNReal.ofReal_mul hg.le,hχ,mul_add (ENNReal.ofReal (x^j))] at de
  have hd' : ENNReal.ofReal (flowG L β) * (c * avg L β (exc L β x j)) ≤
      c^2 * (ENNReal.ofReal B + (ENNReal.ofReal S + ENNReal.ofReal S) + (ENNReal.ofReal R + ENNReal.ofReal B)) := by
    rw [← mul_assoc]
    refine de.trans ?_
    rw [mul_add (c^2), sq c]
    refine add_le_add ?_ (by simpa only [sq] using hU)
    rw [mul_assoc c, mul_add c _ (ENNReal.ofReal S + _), mul_add c (ENNReal.ofReal S)]
    exact mul_le_mul' ((mul_le_mul_left h1 _).trans_eq (one_mul _))
      (add_le_add hv (add_le_add (hs _ (.inl rfl)) (hs _ (.inr rfl))))
  have hv' : ENNReal.ofReal (flowG L β) * (c * avg L β V + pair L β (U L β j)) ≤
      c^2 * (ENNReal.ofReal B + (ENNReal.ofReal R + ENNReal.ofReal B)) := by
    refine ((mul_le_mul_left h1 _).trans_eq (one_mul _)).trans ?_
    rw [mul_add (c^2),sq c,mul_assoc]; exact add_le_add (mul_le_mul_right hv _) (by simpa only [sq] using hU)
  have hx0 : 0 < x := by linarith
  rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hc.le,hχ, ENNReal.ofReal_mul hg.le,
    mul_comm _ (ENNReal.ofReal _ * _),mul_assoc]
  have hp : ENNReal.ofReal (x^p) * pair L β (tail L β x n) ≤
      pair L β (fun A C => V A + U L β j A C + exc L β x j A + exc L β x j C) := by
    unfold pair; rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun A => ?_
    rw [mul_left_comm,← ENNReal.tsum_mul_left]; apply mul_le_mul_right
    exact tsum_le_tsum fun C => by rw [mul_left_comm]; exact mul_le_mul_right (tail_point (by linarith : 1 ≤ x) he A C) _
  rw [pair_add,pair_add,pair_add] at hp
  have hexc := second hL β (exc L β x j) (by
    intro A z
    have ha : D L β x (A.image (· + z)) ↔ D L β x A := by simp only [D,attachRate_translate,Z,Finset.card_image_of_injective _ (add_left_injective z)]
    simp only [exc,ha])
  refine (mul_le_mul_right (hp.trans (add_le_add (add_le_add
    (add_le_add (first hL β V) le_rfl) (first hL β (exc L β x j))) hexc)) _).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add (add_le_add hv' hd') hd').trans_eq ?_
  repeat' first | rw [ENNReal.ofReal_add (by positivity) (by positivity)] | rw [ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_ofNat]; ring

private theorem intensity_margin (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hb0 : 1/2 ≤ (β:ℝ)) : 1/2 + 1/8 ≤ (β:ℝ) := by
  have hb' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have ht : 8/3 < chiReal L β := by
    have h := Real.exp_le_exp.mpr ((Auxiliary269.one_le_entryS0 hL).trans hs)
    rw [flowTime,Real.exp_log (chiReal_pos hb')] at h
    linarith [Real.exp_one_gt_d9]
  have hhalf := Auxiliary269.chiReal_half_le hL
  have hh : 1/2 < (β:ℝ) := hb0.lt_of_ne (by intro he; rw [← he] at ht; linarith)
  have der (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) β) :
      HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x ∧ flowG L x ≤ 1 := by
    have hx0 : 0 < x := by linarith [hx.1]
    have hxc : ENNReal.ofReal x < criticalIntensity L := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb'
    let b : ℝ≥0 := ⟨x,hx0.le⟩
    have hbc : (b:ℝ≥0∞) < criticalIntensity L := by rw [← ENNReal.ofReal_coe_nnreal]; exact hxc
    have hm := (moment_generator hL hbc).2.1
    have hg := Auxiliary49.flowG_pos_of_mean_one hbc hm
    exact ⟨Auxiliary1007.reciprocal_chi_deriv hx0 hxc hg,Auxiliary103.flowG_le_one hL hbc hg hm⟩
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hh (fun x hx => (der x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (der x (Ioo_subset_Icc_self hx)).1)
  have h1 := one_div_le_one_div_of_le (chiReal_pos ((ENNReal.ofReal_le_ofReal hb0).trans_lt hb')) hhalf
  have h2 := one_div_le_one_div_of_le (by norm_num) ht.le
  rw [one_div] at h1
  rw [one_div,one_div] at h2
  have he' := (eq_div_iff (sub_pos.mpr hh).ne').mp he
  change -flowG L x * ((β:ℝ) - 1/2) = (chiReal L β)⁻¹ - (chiReal L (1/2))⁻¹ at he'
  norm_num at h1 h2
  linarith [mul_le_mul_of_nonneg_right (der x (Ioo_subset_Icc_self hx)).2 (sub_nonneg.mpr hb0)]

-- Choose the time gap to meet both the seed growth and the likelihood estimates.
private theorem earlier (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hb0 : 1/2 ≤ (β:ℝ)) (hg : 0 < flowG L β)
    {M x : ℝ} (hM : 2 ≤ M) (hx : 8*M ≤ x) (hB : flowB L β ≤ M) :
    zetaReal L β ≤ (M * (flowG L β * chiReal L β)) ^ 2 ∧
    ∃ y : ℝ≥0, 1/2 ≤ (y:ℝ) ∧ y < β ∧ (β:ℝ)-y = x⁻¹/(flowG L β * chiReal L β) ∧
      ((β:ℝ)-y) * Real.sqrt (x*zetaReal L β) ≤ M := by
  have hh : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hh
  have hz := one_le_zetaReal hh
  have hx1 : 1 ≤ x := by linarith
  unfold flowB flowV at hB
  rw [Real.sqrt_div (by linarith), Real.sqrt_sq hc.le,div_le_iff₀ hg,div_le_iff₀ hc,mul_assoc] at hB
  have hm := Real.one_le_sqrt.mpr hz
  have hgc := mul_pos hg hc
  refine ⟨(Real.sqrt_le_iff.mp hB).2,?_⟩
  let d := x⁻¹ / (flowG L β * chiReal L β)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/8 := by
    rw [show d = 1/(x*(flowG L β * chiReal L β)) by unfold d; field_simp]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [mul_le_mul_of_nonneg_right hx hgc.le])
  have hy : 1/2 ≤ (β:ℝ) - d := by linarith [intensity_margin hL hb hs hb0]
  refine ⟨⟨(β:ℝ)-d,by linarith⟩,hy,show (β:ℝ)-d < β from sub_lt_self _ hd,
    sub_sub_cancel _ _,?_⟩
  change ((β:ℝ)-((β:ℝ)-d)) * _ ≤ _
  rw [sub_sub_cancel,Real.sqrt_mul (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
  unfold d; field_simp
  nlinarith [Real.sqrt_le_self_iff.mpr (.inr hx1)]

-- Pay for the graph and pair normalizations using G ≥ cλ.
private theorem absorb {d G c W γ P : ℝ} {p s : ℕ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c) (hG : c*d ≤ G) (hw : 0 < W)
    (hp : P + (γ+1)*((s:ℝ)+1) ≤ p*γ) :
    s * (d^(-γ))^(s+1) * (W / (G*(d^(-γ))^p)) / G^s ≤ s*W/c^(s+1) * d^P := by
  have hg := (mul_pos hc hd).trans_le hG
  calc
    _ = s * W * (d^(-γ))^(s+1) / (G^(s+1) * (d^(-γ))^p) := by rw [pow_succ G]; field_simp
    _ ≤ s * W * (d^(-γ))^(s+1) / ((c*d)^(s+1) * (d^(-γ))^p) := by gcongr
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),mul_pow c,show (s:ℝ)*W/c^(s+1) * d^P *
        (c^(s+1)*d^(s+1)*(d^(-γ))^p) = s*W*(d^P*d^(s+1)*(d^(-γ))^p) by field_simp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le (-γ) p,← Real.rpow_natCast d (s+1),
        ← Real.rpow_add hd,← Real.rpow_add hd]
      apply Real.rpow_le_rpow_of_exponent_ge hd hd1
      push_cast; linarith

end
end Auxiliary1205
open Auxiliary1205

-- The shell, pair and row premises require a smaller δ than EntryHistory provides.
-- We use the score and seed bounds directly, and condition on the entire exposed tuple.
set_option linter.unusedVariables false in
/-- The edge index distinguishes parallel contacts. The actual leaf cluster sum is evaluated off its
parent; prior deletions can only decrease it. -/
theorem genuine_graph_leaf_sums_and_truncation_of_inputs
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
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
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_attachment_shell_and_pair_row_tails : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    (∀ ε P : ℝ, 0 < ε → ε ≤ 1 / 10 → 0 < P →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let lam := flowLambda L β
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let D (m : ℕ) := finLift (attachRate L β m)
            ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
              volumeBiased L β (fun A => if ENNReal.ofReal z < Z A ∧
                  Z A ≤ ENNReal.ofReal (2 * z) ∧
                  1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then 1 else 0) ≤
                ENNReal.ofReal (C * lam ^ P)) ∧
    (∀ γ P : ℝ, 0 < γ → 0 < P →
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
            let D (m : ℕ) := finLift (attachRate L β m)
            let Dstar := fun A => 1 + D 1 A + D 2 A
            E (fun A C => if ENNReal.ofReal (lam ^ (-γ)) < Y A C * ENNReal.ofReal (Dstar A)
                then 1 else 0) ≤ ENNReal.ofReal (C * lam ^ P)))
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4)
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) (k : ℕ) (hk : 1 ≤ k)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          (∑' y, ENNReal.ofReal (attachWeight L A y) *
            percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (lam ^ γ * zetaReal L β) ≤
              ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
                ENNReal.ofReal (Gχ * lam ^ (-γ) * Z A * attachRate L β 1 A) ∧
          attachMoment L β A k ≤ ENNReal.ofReal (C * Gχ * zetaReal L β ^ k * Z A / flowG L β) := by
  obtain ⟨p,hp⟩ := exists_nat_ge ((P + (γ+1)*((s:ℝ)+1))/γ)
  let n := (∑ i, a i)+(s-1)
  let j := p+n
  have hj : 1 ≤ j := by unfold j n; omega
  obtain ⟨K₁,hK₁,hscore⟩ := pair_score j hj
  obtain ⟨Cs,hCs,hseed⟩ := seed_est M
  obtain ⟨B,hB,Lm,hm⟩ := h_stopped_normalized_volume_moments (k+4*j+1) δ M c₀ K K' hc₀ hc₁
  obtain ⟨cg,hcg,Lg,hgrowth⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  obtain ⟨_,_,Lt,ht⟩ := stopped_history_availability_of_inputs stopped_reciprocal_coupling
    stopped_growth_lower_bound @chi_bijection 0 le_rfl δ M c₀ K K' hc₀ hc₁
  let η := (max (8*M) 1)^(-(1/γ))
  have hmax : 0 < max (8*M) 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨Lo,ho⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < min 1 η by unfold η; positivity)
  let R := K₁*B*M^(2*j)
  let S := Cs*(1+(8^j)^2*B)
  let W := B+(R+B)+2*(B+(S+S)+(R+B))
  refine ⟨max B (s*W / cg^(s+1)), hB.trans_le (le_max_left _ _), 1+Lo+Lt+Lg+Lm, fun L hLL T H β hb hsβ hT => ?_⟩
  have hL : 1 ≤ L := by omega
  have hM := H.1.2.2.1
  have hM0 : 0 < M := by linarith only [hM]
  have hh : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hhalf : entryS0 L/2 ≤ flowTime L β := by linarith only [hsβ,Auxiliary269.one_le_entryS0 hL]
  have hBflow := (H.1.2.2.2 _ β.coe_nonneg hh hhalf hT).2.2.2.2
  obtain ⟨hb12,hb2,_⟩ := (ht L (by omega) T H).2 β hb hhalf hT
  have hl := flowLambda_pos hL (show 0 < (β:ℝ) by linarith only [hb12]) hh
  have hg := Auxiliary49.flowG_pos_of_mean_one hb (moment_generator hL hb).2.1
  have hg1 := Auxiliary103.flowG_le_one hL hb hg (moment_generator hL hb).2.1
  obtain ⟨hl1,hlη⟩ := le_min_iff.mp ((Auxiliary269.lambda_le_of_stopped hL H hb hsβ hT).2.trans (ho L (by omega) hL))
  obtain ⟨b,hb0,hbβ,hbe⟩ := Auxiliary269.exists_entry_time hL hb hsβ
  let b₀ : ℝ≥0 := ⟨b,by linarith only [hb0]⟩
  have hbc : (b₀:ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_le_ofReal hbβ).trans_lt hh
  have hG := (hgrowth L (by omega) T H b₀ hbc hbe β hb hsβ hT).2.2
  have hglo : cg * flowLambda L β ≤ flowG L β := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hcg.le) hG
    simpa using Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num : (0.287:ℝ) ≤ 1)
  let x := flowLambda L β ^ (-γ)
  have hx : 8*M ≤ x := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hl hlη (neg_nonpos.mpr hγ.le))
    unfold η
    rw [← Real.rpow_mul hmax.le,show -(1/γ)* -γ = 1 by field_simp,Real.rpow_one]
    exact le_max_left _ _
  obtain ⟨hscale,y,hy,hyb,hdiff,hgap⟩ := earlier hL hb hsβ hb12 hg hM hx hBflow
  have hx2 : 2 ≤ x := by linarith only [hx,hM]
  have hx0 : 0 < x := by linarith only [hx2]
  specialize hm L (by omega) T H β hb hsβ hT
  have hv (i : ℕ) (hi : i ≤ 4*j) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^i) ≤ ENNReal.ofReal B := by
    obtain ⟨_,h₁,h₂⟩ := hm (i+1) (by omega) (by omega)
    exact h₂.trans_le (ENNReal.ofReal_le_ofReal h₁)
  have rate := rate_moment hL hb hg hM0 hK₁ hB hscale j (hscore hL hb12 hb) ((hm (j+1) (by omega) (by omega)).2.1)
  have hse (m : ℕ) (hm' : m=1 ∨ m=2) :
      ENNReal.ofReal (x^j) * avg L β (big L y β x m) ≤ susceptibility L β * ENNReal.ofReal S := by
    refine hseed hL hb hy hyb hb2 hx0 hgap j m hj (by omega) ?_ hB (hv _ (by rcases hm' with rfl|rfl <;> omega))
    intro A ha
    have hz := zero_lt_one.trans_le (one_le_zetaReal hh)
    have hc := chiReal_pos hh
    have hgc := mul_pos hg hc
    exact (Auxiliary1007.F_bounds L hb hyb.le m hm' _ _ _ x x⁻¹ _ hz hgc
      hdiff.symm (by positivity) (by field_simp; linarith only [hx2]) hx0.le (by field_simp; exact le_rfl) A ha).1
  have hR : 0 < R := by unfold R; positivity
  have hS : 0 < S := by unfold S; positivity
  have hW : 0 < W := by unfold W; positivity
  have htail := tail_bound hL hb hg hg1 hyb.le hx2 hdiff hj (show p+n=j from rfl) hB hR hS
    (avg_vol hb (hv (2*j) (by omega))) rate hse
  constructor
  · refine (graph_bound (γ:=γ) hL hb hg hg1 hl (show 1 ≤ x by linarith only [hx2]) hs loopless connected a hd root
      (H:=W/(flowG L β*x^p)) (by positivity) htail).trans ?_
    exact (absorb hl hl1 hcg hglo hW ((div_le_iff₀ hγ).mp hp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hl.le _))
  · intro A ha
    obtain ⟨hfin,hk',_⟩ := hm k hk (by omega)
    exact ⟨unmarked hb hg hl γ A ha, marked hL hb hg hk hfin (hk'.trans (le_max_left _ _)) A⟩
end Z6
