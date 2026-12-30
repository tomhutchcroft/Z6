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
public import Z6.Foundations.RootedLaw
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZero

/-!
# Fourth moments for the volume-biased shape estimate

Jensen on the ordered pairs in a cluster, followed by rerooting, gives the exact comparison to the
fourth two-point moment. The spatial premise bounds this moment at order two. The volume premise
at order five bounds the biased fourth moment, which enters the final Cauchy–Schwarz inequality.
-/

public section

open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise Topology ComplexConjugate

namespace Z6

private theorem summable_spatial_weight {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Summable (fun x : Site => ‖latticeEuclid x‖ ^ p * (twoPoint L b x).toReal) := by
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
  change (∫⁻ ω, ∑' x : cluster ω 0, w x ∂percolationMeasure L b) < ⊤ at hfin
  rw [Auxiliary853.lintegral_tsum_cluster] at hfin
  simpa only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _)]
    using ENNReal.summable_toReal hfin.ne

/-- Jensen's inequality on the ordered pairs of sites of a finite cluster. -/
private theorem pair_distance_jensen (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ)
    (A : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal ((((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) ≤
      ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n) *
        (((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n))) := by
  classical
  by_cases hA : A = ∅
  · subst A
    simp [Nat.ne_of_gt hn]
  have hcard : 0 < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  let w : ℝ := ((A.card : ℝ) ^ 2)⁻¹
  have hw : 0 ≤ w := by positivity
  have hweight : ∑ _ ∈ A ×ˢ A, w = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← pow_two]
    exact mul_inv_cancel₀ (pow_ne_zero _ hcard.ne')
  have hJ : (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n ≤
      w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n) := by
    have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
      (t := A ×ˢ A) (w := fun _ => w)
      (p := fun uv => ‖latticeEuclid (uv.1 - uv.2)‖ ^ 2)
      (fun _ _ => hw) hweight (fun uv _ => sq_nonneg ‖latticeEuclid (uv.1 - uv.2)‖)
    simpa only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_product, ← pow_mul] using h
  have hsum : ENNReal.ofReal (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n)) =
      ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun u _ => ENNReal.ofReal_sum_of_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _
  calc
    _ = ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) := by
        rw [mul_inv_rev, mul_assoc, mul_pow]
    _ ≤ ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ (by positivity))
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((ξ ^ 2)⁻¹) ^ n),
          ENNReal.ofReal_mul hw, hsum]
        simp only [w, ENNReal.ofReal_inv_of_pos (pow_pos hcard _),
          ENNReal.ofReal_pow hcard.le, ENNReal.ofReal_natCast]

private theorem reroot_pairs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Site → ℝ≥0∞) :
    volumeBiased L β (finLift fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, a (u - v)) =
        (∑' x, a x * twoPoint L β x) / susceptibility L β := by
  classical
  let row (A : Set Site) (v : Site) := ∑' u : Site, A.indicator (fun z => a (z - v)) u
  let F : Set Site × Site → ℝ≥0∞ := fun q => (q.1.encard : ℝ≥0∞)⁻¹ * row q.1 q.2
  have hinv (A : Set Site) (v z : Site) : F ((· + z) '' A, v + z) = F (A, v) := by
    simp only [F, row, (add_left_injective z).encard_image]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun u => ?_
    simp [Set.indicator_apply, add_sub_add_right_eq_sub]
  have hsum (A : Finset Site) : (∑' v : (A : Set Site), row A v) =
      ∑ u ∈ A, ∑ v ∈ A, a (u - v) := by
    refine (Finset.tsum_subtype A (row A)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold row
    rw [← tsum_subtype (A : Set Site) (fun u => a (u - v))]
    exact Finset.tsum_subtype A (fun u => a (u - v))
  calc
    _ = ∫⁻ q, F q ∂rootedLaw L β := by
      rw [lintegral_rootedLaw_eq_volumeBiased hβ]
      unfold volumeBiased
      congr 1
      apply lintegral_congr_ae
      filter_upwards [Auxiliary853.ae_cluster_finset hβ] with ω hω
      obtain ⟨A, hA⟩ := hω
      rw [hA, finLift_coe]
      simp only [F, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.tsum_mul_left, ← mul_assoc, ← pow_two, ← ENNReal.inv_pow, hsum]
    _ = _ := by
      rw [lintegral_rootedLaw_of_invariant hβ F hinv, ← Auxiliary853.lintegral_tsum_cluster]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      dsimp only [F, row]
      rw [← mul_assoc, ENNReal.mul_inv_cancel
        (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, one_mul,
        tsum_subtype (cluster ω 0) a]
      simp only [sub_zero]

private theorem pair_fourth_mean {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : Summable fun x : Site => ‖latticeEuclid x‖ ^ 4 * (twoPoint L β x).toReal) :
    volumeBiased L β (finLift fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ 4)) =
        ENNReal.ofReal (twoPointMoment L β 4) := by
  rw [reroot_pairs hβ (fun x => ENNReal.ofReal (‖latticeEuclid x‖ ^ 4))]
  simp only [twoPointMoment, normalizedTwoPoint, ← mul_div_assoc, tsum_div_const]
  rw [ENNReal.ofReal_div_of_pos (Auxiliary214.chiReal_pos' hβ), Auxiliary214.ofReal_chiReal hβ,
    ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (by positivity) ENNReal.toReal_nonneg) hs]
  congr 1
  exact tsum_congr fun x => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]

private theorem shape_square_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : Summable fun x : Site => ‖latticeEuclid x‖ ^ 4 * (twoPoint L β x).toReal) (ξ : ℝ) :
    let shape := finLift fun A : Finset Site =>
      ((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2
    volumeBiased L β (fun A => ENNReal.ofReal (shape A ^ 2)) ≤
      ENNReal.ofReal (twoPointMoment L β 4 / ξ ^ 4) := by
  intro shape
  let P := fun A : Finset Site => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ 4)
  let c := ((ξ ^ 2)⁻¹) ^ 2
  have hmean : volumeBiased L β (finLift P) = ENNReal.ofReal (twoPointMoment L β 4) :=
    pair_fourth_mean hβ hs
  calc
    _ ≤ volumeBiased L β (fun B => ENNReal.ofReal c * finLift P B) := by
      refine Auxiliary214.volumeBiased_mono _ _ fun B => ?_
      by_cases hB : B.Finite
      · unfold shape
        rw [← hB.coe_toFinset, finLift_coe, finLift_coe]
        exact pair_distance_jensen 2 (by decide) ξ _
      · simp [shape, finLift, hB]
    _ = _ := by
      rw [Auxiliary214.volumeBiased_const_mul' L β _ ENNReal.ofReal_ne_top, hmean,
        ← ENNReal.ofReal_mul (sq_nonneg _), div_eq_inv_mul]
      simp only [inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl]

private theorem mixed_cs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (s : Set Site → ℝ) (hs : ∀ A, 0 ≤ s A) :
    let fourth := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 4))
    let square := volumeBiased L β (fun A => ENNReal.ofReal (s A ^ 2))
    let mixed := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 * s A))
    fourth < ⊤ → square < ⊤ →
      mixed < ⊤ ∧ mixed.toReal ≤ Real.sqrt (fourth.toReal * square.toReal) := by
  intro fourth square mixed hf hsq
  have h : mixed ^ 2 ≤ fourth * square := by
    have hcs := Auxiliary214.volumeBiased_cs hβ
      (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) (fun A => ENNReal.ofReal (s A))
    simpa only [mixed, fourth, square, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (Auxiliary214.normalizedVolume_nonneg hβ _), ENNReal.ofReal_pow (hs _),
      ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl] using hcs
  have hprod := ENNReal.mul_lt_top hf hsq
  constructor
  · by_contra! htop
    have hfin := h.trans_lt hprod
    simp [top_le_iff.mp htop] at hfin
  · apply Real.le_sqrt_of_sq_le
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul] using ENNReal.toReal_mono hprod.ne h

set_option linter.unusedVariables false in
/-- The squared shape moment uses the pair average of squared normalized displacement on each nonempty
finite cluster. -/
theorem clock_biased_cluster_shape_fourth_moment_of_inputs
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
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let ξ := corrLength L β
          let shape := finLift fun A : Finset Site =>
            (((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2)
          let fourth := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 4))
          let square := volumeBiased L β (fun A => ENNReal.ofReal (shape A ^ 2))
          let mixed := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * shape A))
          0 < ξ ∧ 0 < chiReal L β ∧ fourth < ⊤ ∧ mixed < ⊤ ∧ square < ⊤ ∧
          Summable (fun x : Site => ‖latticeEuclid x‖ ^ 4 * (twoPoint L β x).toReal) ∧
          square.toReal ≤ twoPointMoment L β 4 / ξ ^ 4 ∧
          twoPointMoment L β 4 / ξ ^ 4 ≤ C ∧
          mixed.toReal ≤ Real.sqrt (fourth.toReal * square.toReal) ∧
          Real.sqrt (fourth.toReal * square.toReal) ≤ C := by
  obtain ⟨Cs, Ls, hs⟩ :=
    h_uniform_spatial_moments 2 (by decide) δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨Cv, hCv, Lv, hv⟩ :=
    h_stopped_normalized_volume_moments 5 δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  let C := max Cv Cs
  have hC : 0 < C := hCv.trans_le (le_max_left _ _)
  refine ⟨C, hC, max 1 (max Ls Lv), ?_⟩
  intro L hL T hT _ β hβ h₀ ht ξ shape fourth square mixed
  obtain ⟨hL1, hLsv⟩ := max_le_iff.mp hL
  obtain ⟨hLs, hLv⟩ := max_le_iff.mp hLsv
  have hξ : 0 < ξ := Auxiliary853.corrLength_pos_of_flowTime hL1 hβ
    ((one_le_pow₀ (one_le_entryR hL1) (n := 2)).trans h₀)
  -- The spatial premise at n = 2 controls M₄ after discarding the nonnegative σ-term.
  have hm : twoPointMoment L β 4 / ξ ^ 4 ≤ C := by
    refine le_trans ?_ (le_max_right Cv Cs)
    apply (div_le_iff₀ (pow_pos hξ 4)).2
    exact (le_add_of_nonneg_right (Auxiliary383.sigmaMoment_nonneg' hβ 4)).trans
      (hs L hLs T hT β hβ h₀ ht).1
  have hsum := summable_spatial_weight hL1 hβ 4
  have hsq : square ≤ ENNReal.ofReal (twoPointMoment L β 4 / ξ ^ 4) :=
    shape_square_bound hβ hsum ξ
  have hsqfin := hsq.trans_lt ENNReal.ofReal_lt_top
  have hsqreal : square.toReal ≤ twoPointMoment L β 4 / ξ ^ 4 :=
    ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (Auxiliary383.twoPointMoment_nonneg' L β 4) (pow_pos hξ 4).le) hsq
  -- Volume bias shifts the moment index by one.
  obtain ⟨_, hz, he⟩ := hv L hLv T hT β hβ h₀ ht 5 (by decide) le_rfl
  have hfourth : fourth ≤ ENNReal.ofReal C := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hz.trans (le_max_left _ _)))
    rw [← he]
    refine le_of_eq (congrArg (volumeBiased L β) (funext fun A => ?_))
    exact ENNReal.ofReal_pow (Auxiliary214.normalizedVolume_nonneg hβ A) 4
  have hffin := hfourth.trans_lt ENNReal.ofReal_lt_top
  have hfreal := ENNReal.toReal_le_of_le_ofReal hC.le hfourth
  have hshape (A : Set Site) : 0 ≤ shape A := by
    unfold shape finLift
    split
    · positivity
    · exact le_rfl
  obtain ⟨hmfin, hcs⟩ := mixed_cs hβ shape hshape hffin hsqfin
  refine ⟨hξ, Auxiliary214.chiReal_pos' hβ, hffin, hmfin, hsqfin, hsum, hsqreal, hm, hcs,
    Real.sqrt_le_iff.mpr ⟨hC.le, ?_⟩⟩
  rw [sq]
  exact mul_le_mul hfreal (hsqreal.trans hm) ENNReal.toReal_nonneg hC.le

end Z6
