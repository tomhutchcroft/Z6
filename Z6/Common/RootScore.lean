module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Proofs.MarkedTransformMergerEquationAux
import Z6.Proofs.TwiceVolumeMarkedRatioFlowAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Evolution.Generator
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.RootedLaw

/-!
# Differentiating a root score off a finite set

Restrict the box to the undeleted vertices. Extending the score by discarding deleted vertices
makes the extra rows in the closed configuration zero. The original lattice tail estimates then
control the error uniformly.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary920

open Auxiliary2965 (Site Config size measurable_size)
open Auxiliary818 (window window_measurable window_le boxSites)
open Auxiliary852.MarkedTransform

private theorem finiteFlux_continuous (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (F : Set Site → ℝ) : Continuous (finiteFlux L S F) :=
  Auxiliary833.Box.finiteFlux_continuous L S h0 F

private theorem window_diff (S U : Finset Site) (ω : Config) :
    window (S \ U) ω = window S (closeAt U ω) := by
  classical
  funext e
  simp only [window, closeAt, Finset.mem_sdiff]
  split_ifs <;> first | rfl | grind

private theorem avoid (U : Finset Site) (ω : Config) {x : Site} (hx : x ∉ U) :
    cluster (closeAt U ω) x \ (U : Set Site) = cluster (closeAt U ω) x :=
  Set.Subset.antisymm sdiff_subset fun _ hy => ⟨hy, Auxiliary49.not_mem_of_mem_cluster_closeAt hx hy⟩

private theorem deleted (U : Finset Site) (ω : Config) {b : Site} (hb : b ∈ U) :
    cluster (closeAt U ω) b ⊆ (U : Set Site) := by
  intro y hy
  by_contra hn
  exact Auxiliary49.not_mem_of_mem_cluster_closeAt hn ((mem_cluster_comm _ _ _).mp hy) hb

-- An edge ending in U contributes no gain, even before passing to the limit.
private theorem row_closed (S U : Finset Site) (h0 : (0 : Site) ∉ U)
    (F : Set Site → ℝ) (hignore : ∀ A B : Set Site, A.Finite → B.Finite →
      B ⊆ (U : Set Site) → F (A ∪ B) = F A)
    (L : ℕ) (ω : Config) (a b : Site) :
    finiteRow L (S \ U) F ω a b = finiteRow L S F (closeAt U ω) a b := by
  classical
  have he : window S (closeAt U ω) = closeAt U (window S ω) := by
    funext e
    simp only [window, closeAt]
    split_ifs <;> rfl
  simp only [finiteRow, window_diff, he, Finset.mem_sdiff]
  by_cases ha : a ∈ U
  · have hn : a ∉ cluster (closeAt U (window S ω)) 0 :=
      fun h => Auxiliary49.not_mem_of_mem_cluster_closeAt h0 h ha
    simp [ha, row, hn]
  by_cases hb : b ∈ U
  · have hg : gain F (cluster (closeAt U (window S ω)) 0)
        (cluster (closeAt U (window S ω)) b) = 0 := by
      unfold gain
      split_ifs with h
      · exact sub_eq_zero.mpr (hignore _ _ h.1 h.2 (deleted U _ hb))
      · rfl
    simp [hb, row, hg]
  simp [ha, hb]

private noncomputable def offFlux (U : Finset Site) (L : ℕ) (F : Set Site → ℝ) (t : ℝ) :=
  ∫ ω, ∑' a : Site, ∑' b : Site, row L F (closeAt U ω) a b ∂percolationMeasure L t.toNNReal

private theorem finite_bound (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b‖ₑ ≤ 2 * Auxiliary818.env L p ω a b :=
  (Auxiliary833.Box.finiteRow_bound L p S hF ω a b).trans_eq (Auxiliary833.Box.envelope_eq _ _ _ _ _)

private theorem closed_bound (L p : ℕ) (U : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖row L F (closeAt U ω) a b‖ₑ ≤ 2 * Auxiliary818.env L p ω a b :=
  (row_bound L p hF _ _ _).trans (mul_le_mul_right (Auxiliary818.env_mono L p a b (Auxiliary13.closeAt_le U ω)) 2)

private theorem measurable_box (L : ℕ) (S : Finset Site) (F : Set Site → ℝ) (a b : Site) :
    Measurable fun ω => finiteRow L S F ω a b :=
  Auxiliary833.Box.measurable_finiteRow L S F a b

private theorem flux_uniform (U : Finset Site) (h0 : (0 : Site) ∉ U) {L : ℕ}
    (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (hignore : ∀ A B : Set Site, A.Finite → B.Finite → B ⊆ (U : Set Site) → F (A ∪ B) = F A) :
    TendstoUniformlyOn (fun n => finiteFlux L (boxSites n \ U) F) (offFlux U L F)
      atTop (Icc 0 (b : ℝ)) := by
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
  have hd := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hscaled
  simp only [ENNReal.toReal_zero, Function.comp_def] at hd
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn t ht
  let μ := percolationMeasure L t.toNNReal
  let W (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (boxSites n \ U) F ω a c
  let V (ω : Config) := ∑' a : Site, ∑' c : Site, row L F (closeAt U ω) a c
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hE : (∫⁻ ω, E ω ∂μ) < ⊤ :=
    lintegral_envelope_lt_top p hL ((ENNReal.coe_le_coe.2 hμ).trans_lt hb)
  have hW : Integrable W μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_box L (boxSites n \ U) F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (finite_bound L p (boxSites n \ U) hF ω)).trans_lt hE⟩
  have hV : Integrable V μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    (measurable_row L F a c).comp (measurable_closeAt U)).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (closed_bound L p U hF ω)).trans_lt hE⟩
  have hcompare : ‖∫ ω, (W ω - V ω) ∂μ‖ₑ ≤ 4 * ∫⁻ ω, D n ω ∂percolationMeasure L b := by
    rw [← lintegral_const_mul _ (hDm n)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae (g := fun ω => 4 * D n ω) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [W, V]
      rw [Auxiliary833.Box.sum_sub_of_bound (finite_bound L p (boxSites n \ U) hF ω) (closed_bound L p U hF ω) hf]
      simp_rw [D, ← ENNReal.tsum_mul_left]
      refine sum_bound fun a c => ?_
      rw [row_closed _ _ h0 F hignore]
      exact (Auxiliary833.Box.row_error L p (boxSites n) hF (closeAt U ω) a c).trans
        (mul_le_mul_right (Auxiliary818.tailRow_mono L p _ a c (Auxiliary13.closeAt_le U ω)) _)
    · exact Auxiliary833.Box.monotone_percolation_integral hμ (measurable_const.mul (hDm n))
        (fun _ _ h => mul_le_mul_right (hmono n h) 4)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, W ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hW hV]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp : (4 : ℝ≥0∞) ≠ ⊤) (hfin n).ne) hcompare
  exact (show ‖∫ ω, (W ω - V ω) ∂μ‖ ≤ _ by simpa using hr).trans_lt hn

private theorem score_limit (U : Finset Site) {L : ℕ} (p : ℕ) (hp : 1 ≤ p) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    Tendsto (fun n => finiteScore L (boxSites n \ U) F β) atTop
      (𝓝 (∫ ω, F (cluster (closeAt U ω) 0) ∂percolationMeasure L β)) := by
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
  simp only [finiteScore, Real.toNNReal_coe]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hs ?_
  · exact Eventually.of_forall fun n => (hme.comp (window_measurable _)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    rw [ENNReal.toReal_pow]
    refine (hF _).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hω ?_) _)
    exact ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono (window_le _ ω) 0))
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    apply tendsto_const_nhds.congr'
    have hf := (hω 0).subset (cluster_mono (Auxiliary13.closeAt_le U ω) 0)
    filter_upwards [Auxiliary818.eventually_subset_boxSites hf] with n hn
    rw [window_diff, Auxiliary818.cluster_window_eq _ _ _ hn]

private theorem closed_derivative (U : Finset Site) (h0 : (0 : Site) ∉ U) {L : ℕ}
    (p : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (hignore : ∀ A B : Set Site, A.Finite → B.Finite → B ⊆ (U : Set Site) → F (A ∪ B) = F A)
    {β b : ℝ≥0} (hβb : β < b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) 0) ∂percolationMeasure L t.toNNReal)
      (offFlux U L F β) (Ici 0) β := by
  have hmem (n : ℕ) : (0 : Site) ∈ boxSites n \ U :=
    Finset.mem_sdiff.mpr ⟨Auxiliary818.zero_boxSites n, h0⟩
  have hgen : FiniteGenerator.{0} := fun _ _ _ J hJ f _ ht => merger_generator_deriv J hJ f ht
  refine Auxiliary818.hasDerivWithinAt_of_flux_limit _ (offFlux U L F)
    (fun n => finiteScore L (boxSites n \ U) F) (fun n => finiteFlux L (boxSites n \ U) F)
    (β := (β : ℝ)) (b := (b : ℝ)) β.coe_nonneg (by exact_mod_cast hβb)
    (fun n => finiteFlux_continuous L _ (hmem n) F)
    (fun n t ht => finite_derivative_within hgen L _ (hmem n) F ht)
    (flux_uniform U h0 p hL hb hF hignore) ?_ ?_
  · intro t ht
    have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
    have h := score_limit U p hp ((ENNReal.coe_le_coe.2 htb).trans_lt hb) hF
    rwa [Real.coe_toNNReal t ht.1] at h
  · intro t
    unfold offFlux
    congr 2
    rcases le_total t 0 with h | h
    · simp [max_eq_right h, Real.toNNReal_of_nonpos h]
    · simp [max_eq_left h]

-- Guard the original score only after removing deleted sites from its argument.
-- The additional finiteness test gives the bound on all sets, including infinite ones.
private noncomputable def normalized (U : Finset Site) (K : ℝ) (F : Set Site → ℝ)
    (A : Set Site) : ℝ :=
  open Classical in
  if A.Finite ∧ (A \ (U : Set Site)).Nonempty then F (A \ (U : Set Site)) / max K 1 else 0

private theorem normalized_ignore (U : Finset Site) (K : ℝ) (F : Set Site → ℝ)
    (A B : Set Site) (hA : A.Finite) (hB : B.Finite) (h : B ⊆ (U : Set Site)) :
    normalized U K F (A ∪ B) = normalized U K F A := by
  have he : (A ∪ B) \ (U : Set Site) = A \ (U : Set Site) := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨hab, hn⟩ => ⟨hab.resolve_right (mt (@h y) hn), hn⟩, fun ⟨ha, hn⟩ =>
      ⟨Or.inl ha, hn⟩⟩
  unfold normalized
  split_ifs with h₁ h₂ h₂
  · rw [he]
  · exact (h₂ ⟨hA, he ▸ h₁.2⟩).elim
  · exact (h₁ ⟨hA.union hB, he.symm ▸ h₂.2⟩).elim
  · rfl

private theorem normalized_bound (U : Finset Site) (p : ℕ) (K : ℝ) {F : Set Site → ℝ}
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p)
    (A : Set Site) : ‖normalized U K F A‖ ≤ (size A).toReal ^ p := by
  classical
  unfold normalized
  have hk : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  split_ifs with h
  · rw [norm_div, Real.norm_of_nonneg hk.le, div_le_iff₀ hk, mul_comm]
    refine (hF _ (h.1.subset sdiff_subset) h.2).trans ?_
    apply mul_le_mul (le_max_left _ _) _ (by positivity) hk.le
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    exact ENNReal.toReal_mono (by simp [size, h.1])
      (ENat.toENNReal_le.2 (Set.encard_le_encard sdiff_subset))
  · rw [norm_zero]
    positivity

private theorem normalized_eq (U : Finset Site) (K : ℝ) (F : Set Site → ℝ)
    {A : Set Site} (hA : A.Finite) (hne : A.Nonempty) (ha : A \ (U : Set Site) = A) :
    max K 1 * normalized U K F A = F A := by
  have hk : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  simp only [normalized, ha, hA, hne, and_self, ite_true, mul_div_cancel₀ _ hk.ne']

private theorem sum_off (U : Finset Site) (ω : Config) (A : Set Site) (g : Set Site → ℝ)
    (hg : ∀ B : Set Site, B ⊆ (U : Set Site) → g B = 0) :
    (∑' B : {B : Set Site // B ∈ clusters (closeAt U ω) ∧ B ≠ A}, g B) =
      ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ A}, g B := by
  classical
  change (∑' B : ↥{B | B ∈ clusters (closeAt U ω) ∧ B ≠ A}, g B) =
    ∑' B : ↥{B | B ∈ clustersOff U ω ∧ B ≠ A}, g B
  rw [tsum_subtype {B | B ∈ clusters (closeAt U ω) ∧ B ≠ A} g,
      tsum_subtype {B | B ∈ clustersOff U ω ∧ B ≠ A} g]
  refine tsum_congr fun B => ?_
  simp only [indicator_apply, mem_ofPred_eq]
  have him : B ∈ clustersOff U ω → B ∈ clusters (closeAt U ω) := by
    rintro ⟨x, _, hx⟩
    exact ⟨x, hx.symm⟩
  split_ifs with h h' h'
  · rfl
  · obtain ⟨⟨x, rfl⟩, hn⟩ := h
    exact hg _ (deleted U ω (b := x) (by
      by_contra hx
      exact h' ⟨⟨x, hx, rfl⟩, hn⟩))
  · exact (h ⟨him h'.1, h'.2⟩).elim
  · rfl

private noncomputable def offSum (L : ℕ) (U : Finset Site) (F : Set Site → ℝ)
    (ω : Config) (A : Set Site) : ℝ :=
  ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ A},
    (mergeRate L A B).toReal * (F (A ∪ B) - F A)

private theorem unscale_sum (L : ℕ) (U : Finset Site) (K : ℝ) (F : Set Site → ℝ)
    (ω : Config) (hfin : ∀ x, (cluster (closeAt U ω) x).Finite)
    {A : Set Site} (hA : A.Finite) (hne : A.Nonempty) (ha : A \ (U : Set Site) = A) :
    max K 1 * (∑' B : {B : Set Site // B ∈ clusters (closeAt U ω) ∧ B ≠ A},
      (mergeRate L A B).toReal * (normalized U K F (A ∪ B) - normalized U K F A)) =
      offSum L U F ω A := by
  let g (B : Set Site) :=
    (mergeRate L A B).toReal * (normalized U K F (A ∪ B) - normalized U K F A)
  have hz (B : Set Site) (hB : B ⊆ (U : Set Site)) : g B = 0 := by
    simp only [g, normalized_ignore U K F A B hA (U.finite_toSet.subset hB) hB,
      sub_self, mul_zero]
  rw [sum_off U ω A g hz, ← tsum_mul_left]
  unfold offSum
  refine tsum_congr fun B => ?_
  obtain ⟨x, hx, he⟩ := B.2.1
  have hb : (B : Set Site).Finite := he.symm ▸ hfin x
  have hu : (A ∪ (B : Set Site)) \ (U : Set Site) = A ∪ (B : Set Site) := by
    rw [Set.union_sdiff_distrib, ha, he, avoid U ω hx]
  dsimp only [g]
  rw [mul_left_comm, mul_sub, normalized_eq U K F (hA.union hb) (hne.mono subset_union_left) hu,
    normalized_eq U K F hA hne ha]

private theorem flux_eq {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (K : ℝ) {F : Set Site → ℝ}
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p)
    (U : Finset Site) (h0 : (0 : Site) ∉ U)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    max K 1 * offFlux U L (normalized U K F) β =
      ∫ ω, offSum L U F ω (cluster (closeAt U ω) 0) ∂percolationMeasure L β := by
  have hm : Measurable fun ω : Config => ∑' a : Site, ∑' c : Site, 2 * Auxiliary818.env L p ω a c :=
    Measurable.tsum fun a => Measurable.tsum fun c =>
      measurable_const.mul (Auxiliary818.measurable_env L p a c)
  rw [offFlux, Real.toNNReal_coe, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ,
    ae_lt_top hm (lintegral_envelope_lt_top p hL hβ).ne] with ω hf he
  have hfin (x : Site) := (hf x).subset (cluster_mono (Auxiliary13.closeAt_le U ω) x)
  have hE : (∑' a : Site, ∑' c : Site, 2 * Auxiliary818.env L p (closeAt U ω) a c) ≠ ⊤ :=
    ne_top_of_le_ne_top he.ne (tsum_le_tsum fun a => tsum_le_tsum fun c =>
      mul_le_mul_right (Auxiliary818.env_mono L p a c (Auxiliary13.closeAt_le U ω)) _)
  rw [(flux_row_eq L p (normalized_bound U p K hF) _ hfin hE).2]
  exact unscale_sum L U K F ω hfin (hfin 0) ⟨0, mem_cluster_self _ _⟩ (avoid U ω h0)

-- Undo the normalization throughout a neighborhood bounded by a subcritical b.
private theorem derivative_zero {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p) (K : ℝ)
    {F : Set Site → ℝ}
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p)
    (U : Finset Site) (h0 : (0 : Site) ∉ U)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) 0) ∂percolationMeasure L t.toNNReal)
      (∫ ω, offSum L U F ω (cluster (closeAt U ω) 0) ∂percolationMeasure L β)
      (Ici 0) (β : ℝ) := by
  obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hlt : β < b := ENNReal.coe_lt_coe.mp hβb
  have hd := (closed_derivative U h0 p hp hL (normalized_bound U p K hF)
    (normalized_ignore U K F) hlt hb).const_mul (max K 1)
  rw [flux_eq hL p K hF U h0 hβ] at hd
  refine hd.congr_of_eventuallyEq_of_mem ?_ β.coe_nonneg
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (β : ℝ) < b by exact_mod_cast hlt))]
    with t ht
  have ht' : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.le
  have htβ := (ENNReal.coe_le_coe.mpr ht').trans_lt hb
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite htβ] with ω hf
  exact (normalized_eq U K F ((hf 0).subset (cluster_mono (Auxiliary13.closeAt_le U ω) 0))
    ⟨0, mem_cluster_self _ _⟩ (avoid U ω h0)).symm

private theorem cluster_translate (U : Finset Site) (ω : Config) (u x : Site) :
    cluster (closeAt (U.image (· + x)) (shiftConfig x ω)) (u + x) =
      (· + x) '' cluster (closeAt U ω) u := by
  rw [Auxiliary276.closeAt_shiftConfig, cluster_shiftConfig]

private theorem sum_translate (L : ℕ) (U : Finset Site) (x : Site) (F : Set Site → ℝ)
    (ω : Config) (A : Set Site) :
    offSum L (U.image (· + x)) F (shiftConfig x ω) ((· + x) '' A) =
      offSum L U (fun C => F ((· + x) '' C)) ω A := by
  let e := (Equiv.addRight x).setCongr
  have he (B : Set Site) : e B ∈ clustersOff (U.image (· + x)) (shiftConfig x ω) ↔
      B ∈ clustersOff U ω := by
    constructor
    · rintro ⟨y, hy, hB⟩
      refine ⟨y - x, fun h => hy (by simpa using Finset.mem_image_of_mem (· + x) h),
        e.injective ?_⟩
      change e B = (· + x) '' cluster (closeAt U ω) (y - x)
      rwa [← cluster_translate, sub_add_cancel]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y + x, ?_, (cluster_translate U ω y x).symm⟩
      rintro h
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h
      exact hy ((add_right_cancel heq : z = y) ▸ hz)
  let E := e.subtypeEquiv (p := fun B => B ∈ clustersOff U ω ∧ B ≠ A)
    (q := fun B => B ∈ clustersOff (U.image (· + x)) (shiftConfig x ω) ∧ B ≠ e A)
    (fun B => and_congr (he B).symm e.injective.ne_iff.symm)
  unfold offSum
  refine (E.tsum_eq (fun B => (mergeRate L (e A) B).toReal * (F (e A ∪ B) - F (e A)))).symm.trans ?_
  refine tsum_congr fun B => ?_
  change (mergeRate L ((· + x) '' A) ((· + x) '' (B : Set Site))).toReal *
    (F (((· + x) '' A) ∪ (· + x) '' (B : Set Site)) - F ((· + x) '' A)) = _
  rw [Auxiliary45.mergeRate_shift, ← Set.image_union]

private theorem derivative_translate {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p) (K : ℝ)
    {F : Set Site → ℝ}
    (hF : ∀ A : Set Site, A.Finite → A.Nonempty → ‖F A‖ ≤ K * (size A).toReal ^ p)
    (U : Finset Site) (h0 : (0 : Site) ∉ U) (x : Site)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ ω, F (cluster (closeAt (U.image (· + x)) ω) x)
        ∂percolationMeasure L t.toNNReal)
      (∫ ω, offSum L (U.image (· + x)) F ω (cluster (closeAt (U.image (· + x)) ω) x)
        ∂percolationMeasure L β) (Ici 0) (β : ℝ) := by
  let G (A : Set Site) := F ((· + x) '' A)
  have hG (A : Set Site) (hf : A.Finite) (hn : A.Nonempty) :
      ‖G A‖ ≤ K * (size A).toReal ^ p := by
    simpa only [G, size, (add_left_injective x).encard_image] using
      hF ((· + x) '' A) (hf.image _) (hn.image _)
  have hc (ω : Config) :
      cluster (closeAt (U.image (· + x)) (shiftConfig x ω)) x =
        (· + x) '' cluster (closeAt U ω) 0 := by
    simpa only [zero_add] using cluster_translate U ω 0 x
  rw [← (measurePreserving_shiftConfig L β x).integral_comp'
    (fun ω => offSum L (U.image (· + x)) F ω (cluster (closeAt (U.image (· + x)) ω) x))]
  simp_rw [hc, sum_translate]
  refine (derivative_zero hL p hp K hG U h0 hβ).congr_of_mem ?_ β.coe_nonneg
  intro t _
  rw [← (measurePreserving_shiftConfig L t.toNNReal x).integral_comp'
    (fun ω => F (cluster (closeAt (U.image (· + x)) ω) x))]
  simp only [hc, G]

end Z6.Auxiliary920

namespace Z6.Common.RootScore

open Z6.Auxiliary920

/-- One-sided lattice derivative of `t ↦ 𝔼_t F(K_x^U)` for a polynomially bounded real score of the
root cluster of percolation off the finite set `U`, with the cluster-merger flux. -/
theorem rootScoreOff_hasDerivWithinAt {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {F : Set (Fin 6 → ℤ) → ℝ} (K : ℝ)
    (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
          (mergeRate L (cluster (closeAt U ω) x) B).toReal *
            (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
        ∂percolationMeasure L β)
      (Set.Ici 0) (β : ℝ) := by
  let V := U.image (· + -x)
  have h0 : (0 : Fin 6 → ℤ) ∉ V := by
    intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact hx ((sub_eq_zero.mp (show y - x = 0 from he)) ▸ hy)
  have hu : V.image (· + x) = U := by
    simp only [V, Finset.image_image, Function.comp_def, neg_add_cancel_right, Finset.image_id']
  have hd := derivative_translate hL p hp K hF V h0 x hβ
  rw [hu] at hd
  exact hd

theorem rootScore_hasDerivWithinAt {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {F : Set (Fin 6 → ℤ) → ℝ} (K : ℝ)
    (hF : ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, F (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (mergeRate L (cluster ω 0) B).toReal * (F (cluster ω 0 ∪ B) - F (cluster ω 0))
        ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ) := by
  have hc (ω : Bond → Bool) : closeAt ∅ ω = ω := by
    funext e
    simp [closeAt]
  have hs (ω : Bond → Bool) : clustersOff ∅ ω = clusters ω := by
    ext B
    simp only [clustersOff, clusters, mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true, true_and, hc,
      Set.mem_range]
    exact exists_congr fun _ => eq_comm
  have hd := rootScoreOff_hasDerivWithinAt hL p hp K hF ∅ 0 (Finset.notMem_empty _) hβ
  rw [show clustersOff ∅ = clusters from funext hs, show closeAt ∅ = id from funext hc] at hd
  exact hd

end Z6.Common.RootScore
