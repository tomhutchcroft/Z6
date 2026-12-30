module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.RootedLaw
import Z6.Foundations.UniformIntegrability
import Z6.Foundations.FlowVariables
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3

/-!
# Polynomial moments of the labelled displacement

The range input bounds the cost of each contact step. The uniform spatial moments input controls
the two exterior sums and the rerooted seed sum. We work with nonnegative integrals until
finiteness is established.
-/

public section

open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise Topology ComplexConjugate

namespace Z6
namespace Auxiliary699

-- Superadditivity is enough to sum out the clock without assumptions on its fibres.
private theorem sum_integrals_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ ≤ ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

private theorem series_integrals_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ≥0∞) :
    ∑' i, ∫⁻ ω, f i ω ∂μ ≤ ∫⁻ ω, ∑' i, f i ω ∂μ := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s => (sum_integrals_le μ s f).trans
    (lintegral_mono fun ω => sum_le_tsum s)

private theorem clock_mass_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) :
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑' N, F18.seedClockMass L β F E b c N ≤
      percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
        (1 / (F.card : ℝ≥0∞)) := by
  classical
  let μ := percolationMeasure L β
  let S := TreeWitnesses.toBonds F.sym2
  let f (E : Finset Bond) (N : ℕ) (ω : Bond → Bool) : ℝ≥0∞ :=
    finLift (fun K => if K = F ∧ S.filter (fun e => ω e = true) = E ∧ pivotalDist ω b c = N
      then 1 else 0) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞)
  refine (Finset.sum_le_sum (s := S.powerset) fun E _ => series_integrals_le μ (f E)).trans ?_
  refine (sum_integrals_le μ S.powerset (fun E ω => ∑' N, f E N ω)).trans ?_
  rw [mul_comm, ← lintegral_indicator_const (measurableSet_cluster_eq 0 _)]
  apply lintegral_mono_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)).exists_finset_coe
  simp only [f, ← hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    Set.indicator_apply, Set.mem_ofPred_eq, Finset.coe_inj]
  by_cases h : A = F
  · subst A
    rw [Finset.sum_eq_single (S.filter fun e => ω e = true)]
    · rw [tsum_eq_single (pivotalDist ω b c)]
      · simp
      · intro n hn
        simp [Ne.symm hn]
    · intro E _ hE
      simp [Ne.symm hE]
    · exact fun hn => (hn (Finset.mem_powerset.mpr (Finset.filter_subset _ _))).elim
  · simp [h]

private theorem labelled_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Site → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ (F : Finset Site) (b c : Site),
      ∑' p : Site × Site, ENNReal.ofReal (F18.contactSum L F b c fun x y =>
        vertexDeficit L β F x p.1 y p.2) * a (p.2 - p.1) ≤ B * a (c - b)) :
    (∫⁻ q, a (q.2.2.2 - q.2.2.1) ∂clockLabelledMeasure L β) ≤
      B * clusterAverage L β (finLift fun A => ∑ b ∈ A, ∑ c ∈ A, a (c - b)) := by
  have hatom (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
      (∫⁻ q : (Finset Site × Finset Bond) × ℕ × Site × Site, a (q.2.2.2 - q.2.2.1)
        ∂((F18.exteriorLabels L β F b c).map fun p => ((F, E), N, p))) ≤ B * a (c - b) := by
    refine (lintegral_map_le _ (by fun_prop)).trans ?_
    simp only [F18.exteriorLabels, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul]
    exact h F b c
  unfold clockLabelledMeasure F18.seedClockSum clusterAverage
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_comp_cluster_eq_tsum hβ (fun A => finLift
    (fun D => ∑ b ∈ D, ∑ c ∈ D, a (c - b)) A / (A.encard : ℝ≥0∞)), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun F => ?_
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  refine le_trans (b := (∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
     ∑' N, F18.seedClockMass L β F E b c N) * (B * a (c - b))) ?_ ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun E _ => ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun N => mul_le_mul_right (hatom F E b c N) _
  · refine (mul_le_mul_left (clock_mass_le hβ F b c) _).trans_eq ?_
    rw [one_div]
    ac_rfl

-- Reroot the first site of the pair. The row computation follows Spatial/SpatialReroot.
private theorem spatial_identity {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Site → ℝ≥0∞) :
    clusterAverage L β (finLift fun A => ∑ b ∈ A, ∑ c ∈ A, a (c - b)) =
      ∑' x, a x * twoPoint L β x := by
  classical
  let row (A : Set Site) (b : Site) := ∑' c : Site, A.indicator (fun z => a (z - b)) c
  let R : Set Site × Site → ℝ≥0∞ := fun q => row q.1 q.2 / (q.1.encard : ℝ≥0∞)
  have hinv (A : Set Site) (b z : Site) : R ((· + z) '' A, b + z) = R (A, b) := by
    simp only [R, row, (add_left_injective z).encard_image]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun v => ?_
    simp [Set.indicator_apply, add_sub_add_right_eq_sub]
  calc
    _ = ∫⁻ ω, ∑' b : cluster ω 0, R (cluster ω 0, b) ∂percolationMeasure L β := by
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)).exists_finset_coe
      rw [← hA, finLift_coe]
      simp only [R, div_eq_mul_inv, ENNReal.tsum_mul_right]
      congr 1
      refine Eq.trans ?_ (Finset.tsum_subtype A (row A)).symm
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold row
      rw [← tsum_subtype (A : Set Site) (fun c => a (c - b))]
      exact (Finset.tsum_subtype A (fun c => a (c - b))).symm
    _ = ∫⁻ ω, row (cluster ω 0) 0 ∂percolationMeasure L β := by
      rw [lintegral_tsum_cluster_of_invariant hβ R hinv]
      exact lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω =>
        ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω)
    _ = _ := by
      simp only [row, sub_zero]
      change (∫⁻ ω, ∑' x : Site, {η : Bond → Bool | x ∈ cluster η 0}.indicator
        (fun _ => a x) ω ∂percolationMeasure L β) = _
      rw [lintegral_tsum fun x => (measurable_const.indicator
        (measurableSet_mem_cluster x)).aemeasurable]
      simp_rw [lintegral_indicator_const (measurableSet_mem_cluster _), twoPoint]

private theorem seed_real {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (w : Site → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : Summable fun x => w x * (twoPoint L β x).toReal) :
    let seed := finLift fun A : Finset Site => ∑ b ∈ A, ∑ c ∈ A, w (c - b)
    let S := ∑' x, w x * (twoPoint L β x).toReal
    clusterAverage L β (finLift fun A => ∑ b ∈ A, ∑ c ∈ A, ENNReal.ofReal (w (c - b))) =
      ENNReal.ofReal S ∧
    Integrable (fun ω => seed (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧ clusterAverageReal L β seed = S := by
  intro seed S
  let g (A : Set Site) := finLift
    (fun D => ∑ b ∈ D, ∑ c ∈ D, ENNReal.ofReal (w (c - b))) A / (A.encard : ℝ≥0∞)
  have heq : (∫⁻ ω, g (cluster ω 0) ∂percolationMeasure L β) = ENNReal.ofReal S := by
    refine (spatial_identity hβ (fun x => ENNReal.ofReal (w x))).trans ?_
    unfold S
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (hw x) ENNReal.toReal_nonneg) hs]
    exact tsum_congr fun x => by
      rw [ENNReal.ofReal_mul (hw x), ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]
  have hreal (A : Set Site) : seed A / (A.encard : ℝ≥0∞).toReal = (g A).toReal := by
    unfold g
    rw [ENNReal.toReal_div]
    congr 1
    by_cases hA : A.Finite
    · obtain ⟨D, rfl⟩ := hA.exists_finset_coe
      unfold seed
      rw [finLift_coe, finLift_coe]
      have hrow (b : Site) :
          ENNReal.ofReal (∑ c ∈ D, w (c - b)) = ∑ c ∈ D, ENNReal.ofReal (w (c - b)) :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ => hw _
      simp_rw [← hrow]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hw _),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _)]
    · simp [seed, finLift, hA]
  have hm := aemeasurable_comp_cluster' hβ g
  have hf := heq.trans_ne ENNReal.ofReal_ne_top
  refine ⟨heq, ?_, ?_⟩
  · simp_rw [hreal]
    exact integrable_toReal_of_lintegral_ne_top hm hf
  · unfold clusterAverageReal
    simp_rw [hreal]
    rw [integral_toReal hm (ae_lt_top' hm hf), heq, ENNReal.toReal_ofReal
      (tsum_nonneg fun x => mul_nonneg (hw x) ENNReal.toReal_nonneg)]

private theorem summable_twoPoint_moment {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Summable (fun x : Site => ‖latticeEuclid x‖ ^ p * normalizedTwoPoint L b x) := by
  let w (x : Site) := ENNReal.ofReal (‖latticeEuclid x‖ ^ p)
  let F (ω : Bond → Bool) := ∑' x : cluster ω 0, w x
  have hF (ω : Bond → Bool) : F ω =
      ∑' x : Site, {η : Bond → Bool | x ∈ cluster η 0}.indicator (fun _ => w x) ω := by
    change (∑' x : cluster ω 0, w x) = _
    rw [tsum_subtype]
    exact tsum_congr fun _ => rfl
  have hmeas : Measurable F := by
    simp_rw [funext hF]
    exact Measurable.tsum fun x => measurable_const.indicator (measurableSet_mem_cluster x)
  have htend := (subcritical_uniform_integrability hL hb).2.2 p
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  have htail : (∫⁻ ω in {ω | (N : ℝ≥0∞) ≤ F ω}, F ω ∂percolationMeasure L b) < 1 :=
    lt_of_le_of_lt (le_iSup_of_le b (by
      refine le_iSup_of_le (show b ≤ b from le_rfl) ?_
      rfl)) hN
  have hfin : (∫⁻ ω, F ω ∂percolationMeasure L b) < ⊤ := by
    let S := {ω | (N : ℝ≥0∞) ≤ F ω}
    have hS : MeasurableSet S := measurableSet_le measurable_const hmeas
    have hle : (∫⁻ ω in Sᶜ, F ω ∂percolationMeasure L b) ≤ (N : ℝ≥0∞) := by
      calc
        _ ≤ ∫⁻ _ in Sᶜ, (N : ℝ≥0∞) ∂percolationMeasure L b :=
          setLIntegral_mono' hS.compl fun _ hω => le_of_not_ge hω
        _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right zero_le prob_le_one
    rw [← lintegral_add_compl F hS]
    exact ENNReal.add_lt_top.2 ⟨htail.trans (by simp), hle.trans_lt (ENNReal.natCast_lt_top N)⟩
  simp_rw [hF] at hfin
  rw [lintegral_tsum fun x =>
    (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable] at hfin
  simp_rw [lintegral_indicator_const (measurableSet_mem_cluster _)] at hfin
  change (∑' x, w x * twoPoint L b x) < ⊤ at hfin
  have hs := (ENNReal.summable_toReal hfin.ne).div_const (chiReal L b)
  simpa only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
    normalizedTwoPoint, mul_div_assoc] using hs

private theorem one_add_pow_le (p : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ p ≤ 2 ^ p * (1 + r ^ p) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      _ ≤ 2 ^ p * (1 + r ^ p) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr p])
  · calc (1 + r) ^ p ≤ (2 * r) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      _ = 2 ^ p * r ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (1 + r ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private noncomputable def wt (ξ : ℝ) (p : ℕ) (x : Site) : ℝ :=
  (1 + ‖latticeEuclid x‖ / ξ) ^ p

private theorem wt_nonneg {ξ : ℝ} (hξ : 0 < ξ) (p : ℕ) (x : Site) : 0 ≤ wt ξ p x := by
  unfold wt
  positivity

private theorem spatial_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {ξ D : ℝ} (hξ : 0 < ξ)
    {p k : ℕ} (hp : p ≤ k)
    (hm : twoPointMoment L β k + sigmaMoment L β k ≤ D * ξ ^ k) :
    let spatial (x : Site) := wt ξ p x * (twoPoint L β x).toReal
    Summable spatial ∧ (∑' x, spatial x) ≤ 2 ^ k * (1 + |D|) * chiReal L β := by
  intro spatial
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  let μ := normalizedTwoPoint L β
  let m (x : Site) := ‖latticeEuclid x‖ ^ k * μ x
  have hsμ : Summable μ := summable_normalizedTwoPoint hβ
  have hsm : Summable m := summable_twoPoint_moment hL hβ k
  let g (x : Site) := 2 ^ k * (μ x + m x / ξ ^ k) * chiReal L β
  have hsg : Summable g :=
    ((hsμ.add (hsm.div_const _)).mul_left _).mul_right _
  have hle (x : Site) : spatial x ≤ g x := by
    have hr : 0 ≤ ‖latticeEuclid x‖ / ξ := by positivity
    have hw : wt ξ p x ≤ 2 ^ k * (1 + (‖latticeEuclid x‖ / ξ) ^ k) :=
      (pow_le_pow_right₀ (le_add_of_nonneg_right hr) hp).trans (one_add_pow_le k _ hr)
    refine (mul_le_mul_of_nonneg_right hw ENNReal.toReal_nonneg).trans_eq ?_
    dsimp [g, m, μ, normalizedTwoPoint]
    rw [div_pow]
    field_simp
  have hs : Summable spatial := Summable.of_nonneg_of_le
    (fun x => mul_nonneg (wt_nonneg hξ p x) ENNReal.toReal_nonneg) hle hsg
  refine ⟨hs, (hs.tsum_le_tsum hle hsg).trans ?_⟩
  have hd : (∑' x, m x) / ξ ^ k ≤ |D| := by
    refine le_trans ((div_le_iff₀ (pow_pos hξ k)).mpr ?_) (le_abs_self D)
    exact (le_add_of_nonneg_right (Auxiliary383.sigmaMoment_nonneg' hβ k)).trans hm
  unfold g
  rw [tsum_mul_right, tsum_mul_left, hsμ.tsum_add (hsm.div_const _), tsum_div_const,
    show ∑' x, μ x = 1 from tsum_normalizedTwoPoint hβ]
  gcongr

private theorem weight_chain {L : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (hr : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ ξ)
    (p : ℕ) (b c x y u v : Site)
    (hx : 0 < interaction L (x - b)) (hy : 0 < interaction L (y - c)) :
    let a := fun z => ENNReal.ofReal (wt ξ p z)
    a (v - u) ≤ (a (u - x) * a (v - y)) * (ENNReal.ofReal (4 ^ p) * a (c - b)) := by
  intro a
  have hadd (r s : Site) : a (r + s) ≤ a r * a s := by
    unfold a
    rw [← ENNReal.ofReal_mul (wt_nonneg hξ p r)]
    apply ENNReal.ofReal_le_ofReal
    unfold wt
    rw [← mul_pow, show latticeEuclid (r + s) = latticeEuclid r + latticeEuclid s by
      ext i; simp [latticeEuclid]]
    apply pow_le_pow_left₀ (by positivity)
    have h := div_le_div_of_nonneg_right (norm_add_le (latticeEuclid r) (latticeEuclid s)) hξ.le
    rw [add_div] at h
    nlinarith [show 0 ≤ ‖latticeEuclid r‖ / ξ * (‖latticeEuclid s‖ / ξ) by positivity]
  have hneg (z : Site) : a (-z) = a z := by
    simp only [a, wt, show latticeEuclid (-z) = -latticeEuclid z by ext i; simp [latticeEuclid],
      norm_neg]
  have hstep (z : Site) (hz : 0 < interaction L z) : a z ≤ ENNReal.ofReal (2 ^ p) := by
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity)
    linarith [(div_le_one hξ).2 (hr z hz)]
  have hv : a (v - c) ≤ a (v - y) * ENNReal.ofReal (2 ^ p) := by
    rw [show v - c = v - y + (y - c) by abel]
    exact (hadd _ _).trans (mul_le_mul_right (hstep _ hy) _)
  have hu : a (b - u) ≤ a (u - x) * ENNReal.ofReal (2 ^ p) := by
    rw [← neg_sub u b, hneg, show u - b = u - x + (x - b) by abel]
    exact (hadd _ _).trans (mul_le_mul_right (hstep _ hx) _)
  rw [show v - u = (v - c) + (b - u) + (c - b) by abel]
  refine (hadd _ _).trans ((mul_le_mul_left ((hadd _ _).trans (mul_le_mul' hv hu)) _).trans_eq ?_)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ENNReal.ofReal_mul (by positivity)]
  ac_rfl

private theorem deficit_le (L : ℕ) (β : ℝ≥0) (F : Finset Site) (x y u v : Site) :
    ENNReal.ofReal (vertexDeficit L β F x u y v) ≤ twoPoint L β (u - x) * twoPoint L β (v - y) := by
  refine le_trans ?_ (mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β F x u)
    (Auxiliary227.twoPointOff_le_twoPoint L β F y v))
  exact ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)

private theorem exterior_sum_le (L : ℕ) (β : ℝ≥0) (F : Finset Site) (x y : Site)
    (a : Site → ℝ≥0∞) (B : ℝ≥0∞)
    (hw : ∀ u v, a (v - u) ≤ (a (u - x) * a (v - y)) * B) :
    (∑' q : Site × Site, ENNReal.ofReal (vertexDeficit L β F x q.1 y q.2) * a (q.2 - q.1)) ≤
      (∑' z, a z * twoPoint L β z) ^ 2 * B := by
  let g (z : Site) := a z * twoPoint L β z
  have hsum (r : Site) : ∑' u, g (u - r) = ∑' z, g z := (Equiv.subRight r).tsum_eq g
  calc
    _ ≤ ∑' q : Site × Site, g (q.1 - x) * g (q.2 - y) * B := by
      refine tsum_le_tsum fun q => (mul_le_mul' (deficit_le L β F x y q.1 q.2)
        (hw q.1 q.2)).trans_eq ?_
      unfold g
      ac_rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_right, tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, hsum, ENNReal.tsum_mul_right, hsum, pow_two]
      rfl

-- For the real contact sum we only need an upper bound by the nonnegative series.
private theorem lift_sum_le {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact bot_le

private theorem contact_sum_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (F : Finset Site) (b c : Site)
    (a : Site → ℝ≥0∞) (B : ℝ≥0∞)
    (hext : ∀ x y, 0 < interaction L (x - b) → 0 < interaction L (y - c) →
      (∑' q : Site × Site, ENNReal.ofReal (vertexDeficit L β F x q.1 y q.2) * a (q.2 - q.1)) ≤ B) :
    ∑' q : Site × Site, ENNReal.ofReal (F18.contactSum L F b c fun x y =>
        vertexDeficit L β F x q.1 y q.2) * a (q.2 - q.1) ≤ B := by
  let X := {x : Site // x ∉ F}
  let J (r : Site) (x : X) := ENNReal.ofReal (interaction L (x.val - r))
  let D (x y : X) (q : Site × Site) :=
    ENNReal.ofReal (vertexDeficit L β F x.val q.1 y.val q.2) * a (q.2 - q.1)
  have hJ (r : Site) : (∑' x : X, J r x) ≤ 1 := by
    refine le_trans ?_ (Auxiliary2965.rate_row L r hL).le
    exact CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable
  have hn (x y : X) (q : Site × Site) :
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) *
        vertexDeficit L β F x.val q.1 y.val q.2 :=
    mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
  calc
    _ ≤ ∑' q, ∑' x : X, ∑' y : X, J b x * J c y * D x y q := by
      refine tsum_le_tsum fun q => ?_
      unfold F18.contactSum
      refine (mul_le_mul_left (lift_sum_le _ (fun x => tsum_nonneg fun y => hn x y q)) _).trans ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun x => ?_
      refine (mul_le_mul_left (lift_sum_le _ (fun y => hn x y q)) _).trans_eq ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun y => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
        (Bridge.interaction_nonneg L _)), ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
        mul_assoc]
    _ = ∑' x : X, ∑' y : X, J b x * J c y * ∑' q, D x y q := by
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      rw [tsum_comm]
      exact tsum_congr fun y => ENNReal.tsum_mul_left
    _ ≤ ∑' x : X, ∑' y : X, J b x * J c y * B := by
      refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
      by_cases hx : 0 < interaction L (x.val - b)
      · by_cases hy : 0 < interaction L (y.val - c)
        · exact mul_le_mul_right (hext _ _ hx hy) _
        · simp [J, ENNReal.ofReal_of_nonpos (le_of_not_gt hy)]
      · simp [J, ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]
    _ = (∑' x, J b x) * (∑' y, J c y) * B := by
      simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ B := by simpa only [one_mul] using mul_le_mul_left (mul_le_mul' (hJ b) (hJ c)) B

private theorem labelled_real {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {ξ : ℝ} (hξ : 0 < ξ)
    (hr : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ ξ)
    (p : ℕ) {A : ℝ} (hA : 0 < A)
    (hs : Summable fun x => wt ξ p x * (twoPoint L β x).toReal)
    (hb : (∑' x, wt ξ p x * (twoPoint L β x).toReal) ≤ A * chiReal L β) :
    let w := wt ξ p
    let seed := finLift fun F : Finset Site => ∑ b ∈ F, ∑ c ∈ F, w (c - b)
    Integrable (fun q : (Finset Site × Finset Bond) × ℕ × Site × Site =>
        w (q.2.2.2 - q.2.2.1)) (clockLabelledMeasure L β) ∧
      clockLabelledH L β w (fun _ => 1) ≤
        (A ^ 2 * 4 ^ p) * chiReal L β ^ 2 * clusterAverageReal L β seed := by
  intro w seed
  let a (z : Site) := ENNReal.ofReal (w z)
  let D := (A ^ 2 * 4 ^ p) * chiReal L β ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  obtain ⟨hseed, _, hreal⟩ := seed_real hβ w (wt_nonneg hξ p) hs
  have hsum : (∑' z, a z * twoPoint L β z) ≤ ENNReal.ofReal (A * chiReal L β) := by
    rw [← spatial_identity hβ a, hseed]
    exact ENNReal.ofReal_le_ofReal hb
  have hbound : (∫⁻ q, a (q.2.2.2 - q.2.2.1) ∂clockLabelledMeasure L β) ≤
      ENNReal.ofReal (D * clusterAverageReal L β seed) := by
    rw [ENNReal.ofReal_mul hD, hreal, ← hseed]
    apply labelled_le hβ a
    intro F b c
    apply contact_sum_le hL
    intro x y hx hy
    refine (exterior_sum_le L β F x y a (ENNReal.ofReal (4 ^ p) * a (c - b))
      (fun u v => weight_chain hξ hr p b c x y u v hx hy)).trans ?_
    refine (mul_le_mul_left (pow_le_pow_left₀ (by positivity) hsum 2) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold D
    ring
  let f (q : (Finset Site × Finset Bond) × ℕ × Site × Site) := a (q.2.2.2 - q.2.2.1)
  have hf : Measurable f := (measurable_of_countable a).comp
    (show Measurable fun q : (Finset Site × Finset Bond) × ℕ × Site × Site =>
      q.2.2.2 - q.2.2.1 by fun_prop)
  have hfin := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hto (z : Site) : (a z).toReal = w z := ENNReal.toReal_ofReal (wt_nonneg hξ p z)
  constructor
  · simpa only [f, hto] using integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [← integral_toReal hf.aemeasurable (ae_lt_top hf hfin),
      ENNReal.toReal_ofReal (mul_nonneg hD (show 0 ≤ clusterAverageReal L β seed by
        rw [hreal]
        exact tsum_nonneg fun x => mul_nonneg (wt_nonneg hξ p x) ENNReal.toReal_nonneg))] at h
    simpa only [clockLabelledH, mul_one, f, hto] using h

end Auxiliary699

set_option linter.unusedVariables false in
/-- Use the Euclidean interaction range below ξ from the entry history. The unnormalized labelled
moment uses the constant clock test. -/
theorem clock_labelled_displacement_polynomial_moment_of_inputs
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_range_le_corrLength_history : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L βs) ∧
          corrLength L βs ≤ corrLength L βt)
    (j : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let ξ := corrLength L β
          let χ := chiReal L β
          let w (v : Site) : ℝ := (1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j)
          let seed := finLift fun A : Finset Site => ∑ b ∈ A, ∑ c ∈ A, w (c - b)
          let spatial (x : Site) := w x * (twoPoint L β x).toReal
          0 < ξ ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            w (p.2.2.2 - p.2.2.1)) (clockLabelledMeasure L β) ∧
          Integrable (fun ω => seed (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          Summable spatial ∧
          clockLabelledH L β w (fun _ => 1) ≤ C * χ ^ 2 * clusterAverageReal L β seed ∧
          C * χ ^ 2 * clusterAverageReal L β seed = C * χ ^ 2 * (∑' x, spatial x) ∧
          C * χ ^ 2 * (∑' x, spatial x) ≤ C' * χ ^ 3 := by
  -- Taking the next even order includes the constant weight when j = 0.
  obtain ⟨D, L₁, hm⟩ := h_uniform_spatial_moments (j + 1) (by omega)
    δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨L₂, hr⟩ := h_range_le_corrLength_history δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  let A := (2 : ℝ) ^ (2 * (j + 1)) * (1 + |D|)
  let C := A ^ 2 * 4 ^ (2 * j)
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, C * A, hC, mul_pos hC hA, max 1 (max L₁ L₂), ?_⟩
  intro L hL T hE _ β hβ hs ht
  have hL1 : 1 ≤ L := by omega
  have hs' : entryS0 L / 2 ≤ flowTime L β := by
    have h0 : 0 ≤ entryS0 L := sq_nonneg _
    linarith
  have hrange := (hr L (by omega) T hE β β le_rfl hβ hs' ht).1
  have hξ : 0 < corrLength L β := by
    refine lt_of_lt_of_le (norm_pos_iff.mpr ?_) (hrange _ (Foundations.interaction_single_pos hL1))
    intro he
    simpa [latticeEuclid] using congrArg (fun z : EuclideanSpace ℝ (Fin 6) => z 0) he
  have hmom := (hm L (by omega) T hE β hβ hs ht).1
  obtain ⟨hsum, hb⟩ := Auxiliary699.spatial_bound hL1 hβ hξ (p := 2 * j) (by omega) hmom
  obtain ⟨_, hseed, heq⟩ := Auxiliary699.seed_real hβ _ (Auxiliary699.wt_nonneg hξ (2 * j)) hsum
  obtain ⟨hint, hbound⟩ := Auxiliary699.labelled_real hL1 hβ hξ hrange (2 * j) hA hsum hb
  intro ξ χ w seed spatial
  refine ⟨hξ, hint, hseed, hsum, hbound, congrArg (C * χ ^ 2 * ·) heq, ?_⟩
  calc C * χ ^ 2 * (∑' x, spatial x)
      ≤ C * χ ^ 2 * (A * χ) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * A * χ ^ 3 := by ring

end Z6
