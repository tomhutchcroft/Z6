module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Proofs.MarkedTransformMergerEquationAux
import Z6.Proofs.TwiceVolumeMarkedRatioFlowAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux3
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Rerooting
import Z6.Evolution.Generator

/-!
# Uniform control of the merger flux for a root score off a finite set

Restrict the finite boxes to the undeleted sites. Extending the score to ignore deleted singletons
lets the full-space row envelope control both the limiting flux and the truncation error.
Translation brings the root to the origin.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary921

open Auxiliary2965 (Site Config size measurable_size)
open Auxiliary818 (window window_measurable window_le boxSites)
open Auxiliary852.MarkedTransform

private theorem continuous_finite (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (F : Set Site → ℝ) : Continuous (finiteFlux L S F) :=
  Auxiliary833.Box.finiteFlux_continuous L S h0 F

private theorem window_diff (S U : Finset Site) (ω : Config) :
    window (S \ U) ω = window S (closeAt U ω) ∧
    window (S \ U) ω = closeAt U (window S ω) := by
  classical
  have he (e : Bond) : (∀ u ∈ e.1, u ∈ S \ U) ↔
      (∀ u ∈ e.1, u ∈ S) ∧ ¬ ∃ a ∈ U, a ∈ e.1 := by
    simp only [Finset.mem_sdiff]
    grind
  constructor <;> funext e <;> simp only [window, closeAt, he] <;> split_ifs <;> grind

private theorem finiteRow_diff (L : ℕ) (S U : Finset Site) (h0 : (0 : Site) ∉ U)
    {F : Set Site → ℝ} (hd : ∀ A u, u ∈ U → F (insert u A) = F A)
    (ω : Config) (a b : Site) :
    finiteRow L (S \ U) F ω a b = finiteRow L S F (closeAt U ω) a b := by
  classical
  simp only [finiteRow, Finset.mem_sdiff, ← (window_diff S U ω).1, (window_diff S U ω).2]
  by_cases ha : a ∈ U
  · have h : a ∉ cluster (closeAt U (window S ω)) 0 :=
      fun h => Auxiliary49.not_mem_of_mem_cluster_closeAt h0 h ha
    simp [row, h]
  by_cases hb : b ∈ U
  · simp [row, gain, Auxiliary538.cluster_closeAt_of_mem hb, fun A => hd A b hb]
  simp [ha, hb]

private theorem monotone_percolation_integral {L : ℕ} {β b : ℝ≥0} (hβb : β ≤ b)
    {F : Config → ℝ≥0∞} (hm : Measurable F) (hF : Monotone F) :
    (∫⁻ ω, F ω ∂percolationMeasure L β) ≤ ∫⁻ ω, F ω ∂percolationMeasure L b := by
  simp only [Bridge.percolationMeasure_eq_map, lintegral_map hm Bridge.measurable_toBondConfig]
  apply PercLib.Probability.lintegral_prodBernoulli_mono _ _
    (fun e => PercLib.Percolation.Bond.intensityProfile_mono _ hβb e)
    (hm.comp Bridge.measurable_toBondConfig)
  intro ω η h
  apply hF
  intro e
  exact Bool.le_iff_imp.2 fun he => (Bridge.toBondConfig_apply _ _).2
    (h ((Bridge.toBondConfig_apply _ _).1 he))

private noncomputable def majorant (L p : ℕ) (ω : Config) :=
  ∑' a : Site, ∑' c : Site, 2 * Auxiliary818.env L p ω a c

private theorem measurable_majorant (L p : ℕ) : Measurable (majorant L p) :=
  Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_const.mul (Auxiliary818.measurable_env L p a c)

private theorem mono_majorant (L p : ℕ) : Monotone (majorant L p) :=
  fun _ _ h => tsum_le_tsum fun a => tsum_le_tsum fun c =>
    mul_le_mul_right (Auxiliary818.env_mono L p a c h) 2

private noncomputable def rows (L : ℕ) (U : Finset Site) (F : Set Site → ℝ) (ω : Config) :=
  ∑' a : Site, ∑' c : Site, row L F (closeAt U ω) a c

private theorem rows_bound (L p : ℕ) (U : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) :
    ‖rows L U F ω‖ₑ ≤ majorant L p ω :=
  (sum_bound (row_bound L p hF _)).trans (mono_majorant L p (Auxiliary13.closeAt_le U ω))

private theorem rows_integrable {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    Integrable (rows L U F) (percolationMeasure L β) :=
  ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    (measurable_row L F a c).comp (measurable_closeAt U)).aestronglyMeasurable,
    (lintegral_mono (rows_bound L p U hF)).trans_lt (lintegral_envelope_lt_top p hL hβ)⟩

private theorem integral_rows_bound {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : β ≤ b) (U : Finset Site)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    ‖∫ ω, rows L U F ω ∂percolationMeasure L β‖ ≤
      (∫⁻ ω, majorant L p ω ∂percolationMeasure L b).toReal := by
  have h := (eNorm_integral_le_lintegral_eNorm (μ := percolationMeasure L β) (rows L U F)).trans
    ((lintegral_mono (rows_bound L p U hF)).trans
      (monotone_percolation_integral ht (measurable_majorant L p) (mono_majorant L p)))
  simpa [majorant] using ENNReal.toReal_mono (lintegral_envelope_lt_top p hL hb).ne h

private theorem row_error_diff (L p : ℕ) (S U : Finset Site) (h0 : (0 : Site) ∉ U)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (hd : ∀ A u, u ∈ U → F (insert u A) = F A) (ω : Config) (a c : Site) :
    ‖finiteRow L (S \ U) F ω a c - row L F (closeAt U ω) a c‖ₑ ≤
      4 * Auxiliary818.tailRow L p S ω a c := by
  rw [finiteRow_diff L S U h0 hd]
  exact (Auxiliary833.Box.row_error L p S hF (closeAt U ω) a c).trans
    (mul_le_mul_right (Auxiliary818.tailRow_mono L p S a c (Auxiliary13.closeAt_le U ω)) _)

private noncomputable def avg (L : ℕ) (G : Config → ℝ) (t : ℝ) :=
  ∫ ω, G ω ∂percolationMeasure L t.toNNReal

private theorem flux_uniform {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (h0 : (0 : Site) ∉ U)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (hd : ∀ A u, u ∈ U → F (insert u A) = F A) :
    TendstoUniformlyOn (fun n => finiteFlux L (boxSites n \ U) F)
      (avg L (rows L U F)) atTop (Icc 0 (b : ℝ)) := by
  let E (ω : Config) := ∑' a : Site, ∑' c : Site, 2 * Auxiliary818.env L p ω a c
  let D (n : ℕ) (ω : Config) := ∑' a : Site, ∑' c : Site, Auxiliary818.tailRow L p (boxSites n) ω a c
  have hme : Measurable E := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_const.mul (Auxiliary818.measurable_env L p a c)
  have hDm (n : ℕ) : Measurable (D n) := Measurable.tsum fun a => Measurable.tsum fun c =>
    Auxiliary818.measurable_tailRow L p (boxSites n) a c
  have hmono (n : ℕ) : Monotone (D n) := fun _ _ h => tsum_le_tsum fun a => tsum_le_tsum fun c =>
    Auxiliary818.tailRow_mono L p _ a c h
  have hfin (n : ℕ) : (∫⁻ ω, D n ω ∂percolationMeasure L b) < ⊤ := by
    refine (lintegral_mono (g := E) fun ω => tsum_le_tsum fun a => tsum_le_tsum fun c => ?_).trans_lt
      (lintegral_envelope_lt_top p hL hb)
    exact (Auxiliary818.tailRow_le L p _ ω a c).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hD : Tendsto (fun n => ∫⁻ ω, D n ω ∂percolationMeasure L b) atTop (𝓝 0) :=
    Auxiliary818.tail_integral_tendsto hL p hb
  have hscaled : Tendsto (fun n => 4 * ∫⁻ ω, D n ω ∂percolationMeasure L b) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) hD (Or.inr (by simp))
  have htend := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hscaled
  simp only [ENNReal.toReal_zero, Function.comp_def] at htend
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn t ht
  let μ := percolationMeasure L t.toNNReal
  let W (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (boxSites n \ U) F ω a c
  let V := rows L U F
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have ht' := (ENNReal.coe_le_coe.2 hμ).trans_lt hb
  have hE : (∫⁻ ω, E ω ∂μ) < ⊤ := lintegral_envelope_lt_top p hL ht'
  have hw (ω : Config) (a c : Site) :
      ‖finiteRow L (boxSites n \ U) F ω a c‖ₑ ≤ 2 * Auxiliary818.env L p ω a c := by
    rw [← Auxiliary833.Box.envelope_eq]
    exact Auxiliary833.Box.finiteRow_bound L p _ hF ω a c
  have hv (ω : Config) (a c : Site) :
      ‖row L F (closeAt U ω) a c‖ₑ ≤ 2 * Auxiliary818.env L p ω a c :=
    (row_bound L p hF _ a c).trans (mul_le_mul_right (Auxiliary818.env_mono L p a c
      (Auxiliary13.closeAt_le U ω)) 2)
  have hW : Integrable W μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    Auxiliary833.Box.measurable_finiteRow L (boxSites n \ U) F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (hw ω)).trans_lt hE⟩
  have hV : Integrable V μ := rows_integrable p hL ht' U hF
  have hcompare : ‖∫ ω, (W ω - V ω) ∂μ‖ₑ ≤ 4 * ∫⁻ ω, D n ω ∂percolationMeasure L b := by
    rw [← lintegral_const_mul _ (hDm n)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono_ae (g := fun ω => 4 * D n ω) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [W, V, rows]
      rw [Auxiliary833.Box.sum_sub_of_bound (hw ω) (hv ω) hf]
      simp_rw [D, ← ENNReal.tsum_mul_left]
      exact sum_bound (row_error_diff L p _ U h0 hF hd ω)
    · exact monotone_percolation_integral hμ (measurable_const.mul (hDm n))
        (fun _ _ h => mul_le_mul_right (hmono n h) 4)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, W ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hW hV]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp : (4 : ℝ≥0∞) ≠ ⊤) (hfin n).ne) hcompare
  exact (show ‖∫ ω, (W ω - V ω) ∂μ‖ ≤ _ by simpa using hr).trans_lt hn

private theorem score_limit {L : ℕ} (p : ℕ) (hp : 1 ≤ p) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    Tendsto (fun n => finiteScore L (boxSites n \ U) F β) atTop
      (𝓝 (avg L (fun ω => F (cluster (closeAt U ω) 0)) β)) := by
  classical
  have h0 (A : Set Site) (hA : ¬A.Finite) : F A = 0 := by
    have htop : A.encard = ⊤ := Set.encard_eq_top_iff.mpr hA
    exact norm_le_zero_iff.mp (by simpa [size, htop, zero_pow (by omega : p ≠ 0)] using hF A)
  have hme : Measurable fun ω => F (cluster ω 0) := by
    have h := Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if B.Finite then F A else 0) (fun A B hA => by simp [h0 A hA])
      (fun A B hB => by simp [hB]) 0 0
    convert h using 1
    funext ω
    split_ifs with hf
    · rfl
    · exact h0 _ hf
  have hs : Integrable (fun ω => (size (cluster ω 0) ^ p).toReal) (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const p).aemeasurable
      (volumeMoment_lt_top hβ p).ne
  simp only [finiteScore, avg, Real.toNNReal_coe]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hs ?_
  · exact Eventually.of_forall fun n => (hme.comp (window_measurable _)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    rw [ENNReal.toReal_pow]
    refine (hF _).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hω ?_) _)
    exact ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono (window_le _ ω) 0))
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [Auxiliary818.eventually_subset_boxSites (hω 0)] with n hn
    rw [(window_diff (boxSites n) U ω).1, Auxiliary818.cluster_window_eq _ _ _
      ((cluster_mono (Auxiliary13.closeAt_le U ω) 0).trans hn)]

private theorem pass_integral (chi G : ℝ → ℝ) (Fc Ff : ℕ → ℝ → ℝ) {b : ℝ}
    (hcont : ∀ n, Continuous (Ff n))
    (hfinite : ∀ n t, 0 ≤ t → HasDerivWithinAt (Fc n) (Ff n t) (Ici 0) t)
    (hu : TendstoUniformlyOn Ff G atTop (Icc 0 b))
    (hlim : ∀ t ∈ Icc 0 b, Tendsto (fun n => Fc n t) atTop (𝓝 (chi t))) :
    ContinuousOn G (Icc 0 b) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, G u) = chi t - chi s := by
  have hGc : ContinuousOn G (Icc 0 b) := hu.continuousOn
    (Eventually.of_forall fun n => (hcont n).continuousOn).frequently
  have hing (t : ℝ) (ht : t ∈ Icc 0 b) : IntervalIntegrable G volume 0 t :=
    ((hGc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hint (t : ℝ) (ht : t ∈ Icc 0 b) :
      (∫ u in 0..t, G u) = chi t - chi 0 := by
    have hlims : Tendsto (fun n => ∫ u in 0..t, Ff n u) atTop (𝓝 (∫ u in 0..t, G u)) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hden : 0 < t + 1 := by linarith [ht.1]
      have hε' : 0 < ε / (t + 1) := div_pos hε hden
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ hε'] with n hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hcont n).intervalIntegrable _ _)
        (hing t ht)]
      have hB := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun u => Ff n u - G u) (C := ε / (t + 1)) (fun u hu' => by
          rw [uIoc_of_le ht.1] at hu'
          rw [← dist_eq_norm, dist_comm]
          exact (hn u ⟨hu'.1.le, hu'.2.trans ht.2⟩).le)
      rw [sub_zero, abs_of_nonneg ht.1] at hB
      exact hB.trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith)
    have hfin (n : ℕ) : (∫ u in 0..t, Ff n u) = Fc n t - Fc n 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (fun u hu => (hfinite n u hu.1).continuousWithinAt.mono fun v hv => hv.1)
        (fun u hu => (hfinite n u hu.1.le).mono fun v hv => hu.1.le.trans hv.le)
        ((hcont n).intervalIntegrable _ _)
    simp_rw [hfin] at hlims
    exact tendsto_nhds_unique hlims
      ((hlim t ht).sub (hlim 0 ⟨le_rfl, ht.1.trans ht.2⟩))
  refine ⟨hGc, fun s t hs hst ht => ?_⟩
  have hs' : s ∈ Icc 0 b := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 b := ⟨hs.trans hst, ht⟩
  rw [← intervalIntegral.integral_interval_sub_left (hing t ht') (hing s hs'),
    hint t ht', hint s hs']
  ring

private theorem rows_identity {L : ℕ} (p : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (h0 : (0 : Site) ∉ U)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (hd : ∀ A u, u ∈ U → F (insert u A) = F A) :
    let G := avg L (rows L U F)
    let chi := avg L (fun ω => F (cluster (closeAt U ω) 0))
    ContinuousOn G (Icc 0 (b : ℝ)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, G u) = chi t - chi s := by
  have hS (n : ℕ) : (0 : Site) ∈ boxSites n \ U :=
    Finset.mem_sdiff.mpr ⟨Auxiliary818.zero_boxSites n, h0⟩
  refine pass_integral _ _ (fun n => finiteScore L (boxSites n \ U) F)
    (fun n => finiteFlux L (boxSites n \ U) F)
    (fun n => continuous_finite L _ (hS n) F)
    (fun n t ht => finite_derivative_within (@merger_generator_deriv.{0}) L _ (hS n) F ht)
    (flux_uniform p hL hb U h0 hF hd) ?_
  intro t ht
  have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have h := score_limit p hp ((ENNReal.coe_le_coe.2 htb).trans_lt hb) U hF
  rwa [Real.coe_toNNReal t ht.1] at h

private theorem normalize_score (p : ℕ) (U : Finset Site) (K : ℝ) (F : Set Site → ℝ)
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p) :
    0 ≤ K ∧ ∃ G : Set Site → ℝ,
      (∀ A, ‖G A‖ ≤ (size A).toReal ^ p) ∧
      (∀ A u, u ∈ U → G (insert u A) = G A) ∧
      ∀ A : Set Site, A.Finite → A.Nonempty → (∀ a ∈ A, a ∉ U) → F A = K * G A := by
  classical
  have hk : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hF {0} (finite_singleton _) (singleton_nonempty _))
    simpa [size] using h
  let G (A : Set Site) := if A.Finite ∧ (A \ (U : Set Site)).Nonempty then
      F (A \ (U : Set Site)) / K else 0
  refine ⟨hk, G, ?_, ?_, ?_⟩
  · intro A
    unfold G
    split_ifs with h
    · rcases hk.eq_or_lt with hK | hK
      · simp [← hK]
      rw [norm_div, Real.norm_of_nonneg hk, div_le_iff₀ hK, mul_comm]
      refine (hF _ (h.1.sdiff) h.2).trans (mul_le_mul_of_nonneg_left ?_ hk)
      apply pow_le_pow_left₀ ENNReal.toReal_nonneg
      exact ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr h.1.encard_lt_top.ne)
        (ENat.toENNReal_le.mpr (Set.encard_le_encard Set.sdiff_subset))
    · rw [norm_zero]
      positivity
  · intro A u hu
    have he : insert u A \ (U : Set Site) = A \ (U : Set Site) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe]
      grind
    simp only [G, he, Set.finite_insert]
  · intro A hf hn ha
    have he : A \ (U : Set Site) = A :=
      Set.Subset.antisymm Set.sdiff_subset (fun a h => ⟨h, ha a h⟩)
    simp only [G, he, hf, hn, and_self, ↓reduceIte]
    by_cases hK : K = 0
    · have hz := hF A hf hn
      rw [hK, zero_mul] at hz
      rw [hK, zero_mul, norm_le_zero_iff.mp hz]
    · exact (mul_div_cancel₀ _ hK).symm

private noncomputable def offFlux (L : ℕ) (F : Set Site → ℝ) (U : Finset Site)
    (x : Site) (ω : Config) : ℝ :=
  ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
    (mergeRate L (cluster (closeAt U ω) x) B).toReal *
      (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))

private theorem ignore_singletons (L : ℕ) (U : Finset Site) {G : Set Site → ℝ}
    (hd : ∀ A u, u ∈ U → G (insert u A) = G A) (ω : Config) :
    (∑' B : {B : Set Site // B ∈ clusters (closeAt U ω) ∧ B ≠ cluster (closeAt U ω) 0},
      (mergeRate L (cluster (closeAt U ω) 0) B).toReal *
        (G (cluster (closeAt U ω) 0 ∪ B) - G (cluster (closeAt U ω) 0))) =
      offFlux L G U 0 ω := by
  classical
  let A := cluster (closeAt U ω) 0
  let f (B : Set Site) := (mergeRate L A B).toReal * (G (A ∪ B) - G A)
  refine (tsum_subtype {B | B ∈ clusters (closeAt U ω) ∧ B ≠ A} f).trans
    (Eq.trans ?_ (tsum_subtype {B | B ∈ clustersOff U ω ∧ B ≠ A} f).symm)
  refine tsum_congr fun B => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq]
  by_cases he : B ∈ clustersOff U ω ∧ B ≠ A
  · have he' : B ∈ clusters (closeAt U ω) ∧ B ≠ A := by
      obtain ⟨⟨x, _, rfl⟩, h⟩ := he
      exact ⟨⟨x, rfl⟩, h⟩
    rw [ite_eq_left he, ite_eq_left he']
  rw [ite_eq_right he]
  by_cases h : B ∈ clusters (closeAt U ω) ∧ B ≠ A
  · rw [ite_eq_left h]
    obtain ⟨⟨x, rfl⟩, hn⟩ := h
    have hx : x ∈ U := Classical.byContradiction fun hx => he ⟨⟨x, hx, rfl⟩, hn⟩
    simp [f, Auxiliary538.cluster_closeAt_of_mem hx, hd A x hx]
  exact ite_eq_right h
private theorem ae_scaled {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (h0 : (0 : Site) ∉ U)
    {K : ℝ} {F G : Set Site → ℝ} (hG : ∀ A, ‖G A‖ ≤ (size A).toReal ^ p)
    (hd : ∀ A u, u ∈ U → G (insert u A) = G A)
    (he : ∀ A : Set Site, A.Finite → A.Nonempty → (∀ a ∈ A, a ∉ U) → F A = K * G A) :
    ∀ᵐ ω ∂percolationMeasure L β,
      F (cluster (closeAt U ω) 0) = K * G (cluster (closeAt U ω) 0) ∧
      offFlux L F U 0 ω = K * rows L U G ω := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ,
    ae_lt_top (measurable_majorant L p) (lintegral_envelope_lt_top p hL hβ).ne] with ω hf hm
  have hfin (x : Site) : (cluster (closeAt U ω) x).Finite :=
    (hf x).subset (cluster_mono (Auxiliary13.closeAt_le U ω) x)
  have hne : (cluster (closeAt U ω) 0).Nonempty := ⟨0, mem_cluster_self _ _⟩
  have ha := he _ (hfin 0) hne (fun _ hy => Auxiliary49.not_mem_of_mem_cluster_closeAt h0 hy)
  refine ⟨ha, ?_⟩
  have hE := ((mono_majorant L p (Auxiliary13.closeAt_le U ω)).trans_lt hm).ne
  have hr : rows L U G ω = offFlux L G U 0 ω :=
    (flux_row_eq L p hG _ hfin hE).2.trans (ignore_singletons L U hd ω)
  rw [hr, offFlux, offFlux, ← tsum_mul_left]
  refine tsum_congr fun B => ?_
  obtain ⟨B, ⟨x, hx, rfl⟩, _⟩ := B
  have hu := he _ ((hfin 0).union (hfin x)) (hne.mono Set.subset_union_left)
    (fun _ h => h.elim (Auxiliary49.not_mem_of_mem_cluster_closeAt h0)
      (Auxiliary49.not_mem_of_mem_cluster_closeAt hx))
  dsimp only
  rw [hu, ha, ← mul_sub, mul_left_comm]

private def Conclusion (L : ℕ) (b : ℝ≥0) (C K : ℝ) (score flux : Config → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) b, ‖avg L flux t‖ ≤ C * K) ∧
  (∀ t ∈ Icc (0 : ℝ) b, Integrable flux (percolationMeasure L t.toNNReal)) ∧
  ContinuousOn (avg L flux) (Icc 0 (b : ℝ)) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b →
    (∫ u in s..t, avg L flux u) = avg L score t - avg L score s

private theorem at_zero {L : ℕ} (p : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (h0 : (0 : Site) ∉ U)
    (K : ℝ) (F : Set Site → ℝ)
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p) :
    Conclusion L b (∫⁻ ω, majorant L p ω ∂percolationMeasure L b).toReal K
      (fun ω => F (cluster (closeAt U ω) 0)) (offFlux L F U 0) := by
  obtain ⟨hk, G, hG, hd, he⟩ := normalize_score p U K F hF
  have htb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : t.toNNReal ≤ b := by
    simpa using Real.toNNReal_le_toNNReal ht.2
  have hsub (t) (ht : t ∈ Icc (0 : ℝ) b) :=
    (ENNReal.coe_le_coe.mpr (htb t ht)).trans_lt hb
  have hae (t) (ht : t ∈ Icc (0 : ℝ) b) := ae_scaled p hL (hsub t ht) U h0 hG hd he
  have hf : EqOn (avg L (offFlux L F U 0)) (fun t => K * avg L (rows L U G) t)
      (Icc 0 (b : ℝ)) := by
    intro t ht
    dsimp only [avg]
    rw [← integral_const_mul]
    exact integral_congr_ae ((hae t ht).mono fun _ h => h.2)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      avg L (fun ω => F (cluster (closeAt U ω) 0)) t =
        K * avg L (fun ω => G (cluster (closeAt U ω) 0)) t := by
    unfold avg
    rw [← integral_const_mul]
    exact integral_congr_ae ((hae t ht).mono fun _ h => h.1)
  obtain ⟨hc, hi⟩ := rows_identity p hp hL hb U h0 hG hd
  refine ⟨?_, ?_, (continuousOn_const.mul hc).congr hf, ?_⟩
  · intro t ht
    rw [hf ht, norm_mul, Real.norm_of_nonneg hk, mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_rows_bound p hL hb (htb t ht) U hG) hk
  · intro t ht
    refine ((rows_integrable p hL (hsub t ht) U hG).const_mul K).congr ?_
    exact (hae t ht).mono fun _ h => h.2.symm
  · intro s t hs0 hst ht
    have hst' : Set.uIcc s t ⊆ Icc (0 : ℝ) b := by
      rw [uIcc_of_le hst]
      exact Icc_subset_Icc hs0 ht
    rw [intervalIntegral.integral_congr (hf.mono hst'), intervalIntegral.integral_const_mul,
      hi s t hs0 hst ht, hs s ⟨hs0, hst.trans ht⟩, hs t ⟨hs0.trans hst, ht⟩, mul_sub]

private theorem shift_root (U : Finset Site) (x : Site) (ω : Config) :
    cluster (closeAt (U.image (· + x)) (shiftConfig x ω)) x =
      (· + x) '' cluster (closeAt U ω) 0 := by
  rw [Auxiliary227.closeAt_shiftConfig, ← cluster_shiftConfig, zero_add]

private theorem shift_flux (L : ℕ) (F : Set Site → ℝ) (U : Finset Site) (x : Site)
    (ω : Config) :
    offFlux L F (U.image (· + x)) x (shiftConfig x ω) =
      offFlux L (fun A => F ((· + x) '' A)) U 0 ω := by
  let e := (Equiv.addRight x).setCongr
  have he (B : Set Site) : e B ∈ clustersOff (U.image (· + x)) (shiftConfig x ω) ↔
      B ∈ clustersOff U ω := by
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y - x, fun h' => hy ?_, e.injective ?_⟩
      · simpa only [sub_add_cancel] using Finset.mem_image_of_mem (· + x) h'
      · change e B = (· + x) '' cluster (closeAt U ω) (y - x)
        rw [← cluster_shiftConfig, sub_add_cancel, ← Auxiliary227.closeAt_shiftConfig]
        exact h
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y + x, ?_, ?_⟩
      · intro h
        obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
        exact hy (add_right_cancel heq ▸ ha)
      · rw [Auxiliary227.closeAt_shiftConfig, cluster_shiftConfig]
        rfl
  let A := cluster (closeAt U ω) 0
  let E := e.subtypeEquiv (p := fun B => B ∈ clustersOff U ω ∧ B ≠ A)
    (q := fun B => B ∈ clustersOff (U.image (· + x)) (shiftConfig x ω) ∧ B ≠ e A)
    (fun B => and_congr (he B).symm e.injective.ne_iff.symm)
  unfold offFlux
  rw [shift_root]
  refine (E.tsum_eq (fun B => (mergeRate L (e A) B).toReal *
    (F (e A ∪ B) - F (e A)))).symm.trans ?_
  refine tsum_congr fun B => ?_
  change (mergeRate L ((· + x) '' A) ((· + x) '' B.1)).toReal *
      (F (((· + x) '' A) ∪ ((· + x) '' B.1)) - F ((· + x) '' A)) = _
  rw [Auxiliary45.mergeRate_shift, ← Set.image_union]

private theorem shift_conclusion {L : ℕ} {b : ℝ≥0} {C K : ℝ} (x : Site)
    (score flux : Config → ℝ)
    (h : Conclusion L b C K (score ∘ shiftConfig x) (flux ∘ shiftConfig x)) :
    Conclusion L b C K score flux := by
  have hAvg (f : Config → ℝ) : avg L (f ∘ shiftConfig x) = avg L f :=
    funext fun t => (measurePreserving_shiftConfig L t.toNNReal x).integral_comp' f
  unfold Conclusion at h
  rw [hAvg, hAvg] at h
  refine ⟨h.1, fun t ht => ?_, h.2.2⟩
  exact ((measurePreserving_shiftConfig L t.toNNReal x).integrable_comp_emb
    (shiftConfig x).measurableEmbedding).mp (h.2.1 t ht)

private theorem at_root {L : ℕ} (p : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (K : ℝ) (F : Set Site → ℝ)
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p)
    (U : Finset Site) (x : Site) (hx : x ∉ U) :
    Conclusion L b (∫⁻ ω, majorant L p ω ∂percolationMeasure L b).toReal K
      (fun ω => F (cluster (closeAt U ω) x)) (offFlux L F U x) := by
  let V := U.image (· - x)
  have hV : V.image (· + x) = U := by
    rw [Finset.image_image, show ((· + x) ∘ (· - x) : Site → Site) = id from
      funext fun a => sub_add_cancel a x, Finset.image_id]
  have h0 : (0 : Site) ∉ V := by
    intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    exact hx (sub_eq_zero.mp he ▸ ha)
  let G (A : Set Site) := F ((· + x) '' A)
  have hG (A : Set Site) (hf : A.Finite) (hn : A.Nonempty) :
      ‖G A‖ ≤ K * (size A).toReal ^ p := by
    have h := hF _ (hf.image (· + x)) (hn.image _)
    simpa only [size, (add_left_injective x).encard_image] using h
  apply shift_conclusion x
  have hscore : (fun ω => F (cluster (closeAt U ω) x)) ∘ shiftConfig x =
      fun ω => G (cluster (closeAt V ω) 0) := by
    funext ω
    simp only [Function.comp_apply, G, ← shift_root, hV]
  have hflux : offFlux L F U x ∘ shiftConfig x = offFlux L G V 0 := by
    funext ω
    simpa only [hV, G, Function.comp_apply] using shift_flux L F V x ω
  rw [hscore, hflux]
  exact at_zero p hp hL hb V h0 K G hG

end Auxiliary921

namespace Common.RootScore

/-- Uniform flux bound, integrability, continuity and the integrated identity on a compact subcritical
interval `[0, b]`. -/
theorem rootScoreOff_flux_bound_continuous_integral {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∃ C : ℝ, ∀ (K : ℝ) (F : Set (Fin 6 → ℤ) → ℝ),
      (∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
        ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p) →
    ∀ (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ), x ∉ U →
      let score := fun t : ℝ =>
        ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal
      let flux := fun t : ℝ =>
        ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
            (mergeRate L (cluster (closeAt U ω) x) B).toReal *
              (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
          ∂percolationMeasure L t.toNNReal
      (∀ t ∈ Set.Icc (0 : ℝ) b, ‖flux t‖ ≤ C * K) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) b, Integrable (fun ω =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
            (mergeRate L (cluster (closeAt U ω) x) B).toReal *
              (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x)))
          (percolationMeasure L t.toNNReal)) ∧
      ContinuousOn flux (Set.Icc 0 (b : ℝ)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, flux u) = score t - score s := by
  exact ⟨(∫⁻ ω, Auxiliary921.majorant L p ω ∂percolationMeasure L b).toReal,
    Auxiliary921.at_root p hp hL hb⟩

end Common.RootScore
end Z6
