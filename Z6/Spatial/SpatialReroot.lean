module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureVolumeSemigroupMeanAux

/-! # Rerooting spatial moments -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Function

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Sample := (Bond → Bool) × (Bond → Bool)

private noncomputable def displacementWeight (p : ℕ) (z : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (‖latticeEuclid z‖ ^ p)

open Classical in
private noncomputable def radialRow (p : ℕ) (C : Set Site) (u : Site) : ℝ≥0∞ :=
  ∑' v : Site, C.indicator (fun w => displacementWeight p (w - u)) v

private theorem radialRow_measurable (p : ℕ) (u : Site) :
    Measurable fun C : Set Site => radialRow p C u := by
  classical
  exact Measurable.tsum fun v => measurable_const.ite (measurableSet_mem v) measurable_const

private theorem radialRow_shift (p : ℕ) (C : Set Site) (u z : Site) :
    radialRow p ((· + z) '' C) (u + z) = radialRow p C u := by
  classical
  unfold radialRow
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp [Set.indicator_apply, add_sub_add_right_eq_sub]

private theorem radialRow_finset (p : ℕ) (A : Finset Site) (u : Site) :
    radialRow p (A : Set Site) u = ∑ v ∈ A, displacementWeight p (v - u) := by
  classical
  unfold radialRow
  rw [← tsum_subtype (A : Set Site) (fun v => displacementWeight p (v - u))]
  exact Finset.tsum_subtype A (fun v => displacementWeight p (v - u))

private theorem radialRow_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {C : Ω → Set Site} (hC : Measurable C) (p : ℕ) (u : Site) :
    ∫⁻ q, radialRow p (C q) u ∂μ =
      ∑' v : Site, displacementWeight p (v - u) * μ {q | v ∈ C q} := by
  classical
  have hm (v : Site) : MeasurableSet {q | v ∈ C q} := hC (measurableSet_mem v)
  change (∫⁻ q, ∑' v : Site, {r | v ∈ C r}.indicator
    (fun _ => displacementWeight p (v - u)) q ∂μ) = _
  rw [lintegral_tsum fun v => (measurable_const.indicator (hm v)).aemeasurable]
  exact tsum_congr fun v => lintegral_indicator_const (hm v) _

private theorem origin_row_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    (∫⁻ ω, radialRow p (cluster ω 0) 0 ∂percolationMeasure L β) < ⊤ := by
  classical
  refine Foundations.lintegral_lt_top_of_ball_bound hβ _ (C := 6 ^ p)
    (one_le_pow₀ (by norm_num))
    (6 + p) fun ω m hm => ?_
  have hn (v : Site) (hv : v ∈ cluster ω 0) : ‖latticeEuclid v‖ ≤ 6 * (2 * m + 1) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      ∑ i : Fin 6, ‖(latticeEuclid v) i‖ ^ 2 ≤ ∑ _i : Fin 6, (2 * (m : ℝ) + 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := Foundations.abs_le_of_norm_lt (hm v hv) i
        have hi' : (↑(|v i|) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
        have hd : ‖(latticeEuclid v) i‖ ≤ 2 * (m : ℝ) + 1 := by
          simpa only [latticeEuclid, Real.norm_eq_abs, Int.cast_abs] using
            hi'.trans (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        exact pow_le_pow_left₀ (norm_nonneg _) hd _
      _ ≤ (6 * (2 * (m : ℝ) + 1)) ^ 2 := by
        simp
        nlinarith [sq_nonneg (2 * (m : ℝ) + 1)]
  have hc : ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * m + 1) ^ 6) := by
    have h := ENat.toENNReal_le.2 (Foundations.encard_le_of_forall_norm_lt hm)
    refine h.trans_eq ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  simp only [radialRow, sub_zero]
  rw [← tsum_subtype (cluster ω 0) (displacementWeight p)]
  calc
    _ ≤ ∑' _v : cluster ω 0, ENNReal.ofReal ((6 * (2 * m + 1)) ^ p) :=
      tsum_le_tsum fun v => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hn v v.2) _)
    _ = ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal ((6 * (2 * m + 1)) ^ p) :=
      ENNReal.tsum_set_const _ _
    _ ≤ ENNReal.ofReal ((2 * m + 1) ^ 6) * ENNReal.ofReal ((6 * (2 * m + 1)) ^ p) :=
      mul_le_mul_left hc _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_pow, pow_add, mul_left_comm]

private theorem origin_row_mean {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    (∫⁻ ω, radialRow p (cluster ω 0) 0 ∂percolationMeasure L β) / susceptibility L β =
      ENNReal.ofReal (twoPointMoment L β p) := by
  let f := fun v : Site => displacementWeight p v * twoPoint L β v
  have he : ∫⁻ ω, radialRow p (cluster ω 0) 0 ∂percolationMeasure L β = ∑' v, f v := by
    simpa only [twoPoint, f, sub_zero] using
      radialRow_lintegral (percolationMeasure L β) (Bridge.measurable_cluster 0) p 0
  have hf : (∑' v, f v) ≠ ⊤ := (he ▸ origin_row_lt_top hβ p).ne
  have hχ : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hm : twoPointMoment L β p = (∑' v, f v).toReal / (susceptibility L β).toReal := by
    rw [twoPointMoment, ENNReal.tsum_toReal_eq (fun v => ne_top_of_tsum_ne_top hf v),
      ← tsum_div_const]
    exact tsum_congr fun v => by
      simp only [f, displacementWeight, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _), normalizedTwoPoint,
        chiReal_coe, mul_div_assoc]
  rw [he, hm, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hχ (susceptibility_lt_top hβ).ne),
    ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

private theorem earlier_spatial_mean {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    volumeBiased L β (finLift fun A =>
        ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
      ENNReal.ofReal (twoPointMoment L β p) := by
  classical
  let F : Set Site × Site → ℝ≥0∞ := fun q =>
    (q.1.encard : ℝ≥0∞)⁻¹ * radialRow p q.1 q.2
  have hinv (A : Set Site) (u z : Site) : F ((· + z) '' A, u + z) = F (A, u) := by
    simp only [F, (add_left_injective z).encard_image, radialRow_shift]
  have hsum (A : Finset Site) : (∑' w : (A : Set Site), radialRow p A w) =
      ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p) := by
    calc
      _ = ∑ w ∈ A, radialRow p A w := Finset.tsum_subtype A (fun w => radialRow p A w)
      _ = _ := by
        simp only [radialRow_finset, displacementWeight]
        exact Finset.sum_comm
  calc
    _ = ∫⁻ q, F q ∂rootedLaw L β := by
      rw [lintegral_rootedLaw_eq_volumeBiased hβ]
      unfold volumeBiased
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)).exists_finset_coe
      rw [← hA, finLift_coe]
      simp only [F, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.tsum_mul_left, ← mul_assoc, ← pow_two, ← ENNReal.inv_pow, hsum]
    _ = (∫⁻ ω, radialRow p (cluster ω 0) 0 ∂percolationMeasure L β) /
        susceptibility L β := by
      rw [lintegral_rootedLaw_of_invariant hβ F hinv]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      dsimp only [F]
      rw [← mul_assoc, ENNReal.mul_inv_cancel
        (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, one_mul]
    _ = _ := origin_row_mean hβ p

private theorem seedConfig_empty (ω r : Bond → Bool) : seedConfig ∅ ω r = ω := by
  classical
  funext e
  simp [seedConfig]

private theorem measurable_later (A : Finset Site) : Measurable (Auxiliary52.later A) := by
  change Measurable (fun q : Sample => ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a)
  simpa only [seedConfig_empty] using Auxiliary59.measurable_merged A ∅

private abbrev atom (A : Finset Site) : Set (Bond → Bool) :=
  {ω | cluster ω 0 = (A : Set Site)}

private noncomputable abbrev coupledLaw (L : ℕ) (s t : ℝ≥0) : Measure Sample :=
  (percolationMeasure L s).prod (percolationMeasure L (t - s))

private theorem superposed_measurable : Measurable (fun q : Sample => fun e : Bond => q.1 e || q.2 e) := by
  refine measurable_pi_iff.mpr fun e => ?_
  fun_prop

private theorem superposed_shift (q : Sample) (z : Site) :
    (fun e => shiftConfig z q.1 e || shiftConfig z q.2 e) =
      shiftConfig z (fun e => q.1 e || q.2 e) := by
  funext e
  obtain ⟨e', rfl⟩ := (bondTranslate z).surjective e
  simp only [shiftConfig_apply_bondTranslate]

private theorem innerSeedEdges_self (A : Finset Site) :
    Auxiliary59.innerSeedEdges A A = Auxiliary59.innerSeedEdges A ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    change ((∀ z ∈ s(a, b), z ∈ A) ∨ (∀ z ∈ s(a, b), z ∈ A)) ↔
      (∀ z ∈ s(a, b), z ∈ A) ∨ (∀ z ∈ s(a, b), z ∈ (∅ : Finset Site))
    rw [or_self]
    exact ⟨Or.inl, fun h => h.elim id fun he =>
      (Finset.notMem_empty a (he a (Sym2.mem_mk_left a b))).elim⟩

/-- Given the earlier origin cluster, superposition has the wired seed's later cluster law. -/
private theorem conditioned_later_law (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (A : Finset Site) (hA : (0 : Site) ∈ A) :
    ((coupledLaw L s t).restrict (atom A ×ˢ univ)).map
        (fun q : Sample => cluster ((fun e => q.1 e || q.2 e)) 0) =
      percolationMeasure L s (atom A) • (Auxiliary52.seedLaw L s t).map (Auxiliary52.later A) := by
  classical
  let μA := (coupledLaw L s t).restrict (atom A ×ˢ univ)
  let wire := fun q : Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges A A) (closeAt A q.1) q.2
  have hm : Measurable wire := (Auxiliary59.measurable_forcedUnion _).comp
    (((measurable_closeAt A).comp measurable_fst).prodMk measurable_snd)
  have hcfg : μA.map wire =
      percolationMeasure L s (atom A) • (Auxiliary52.seedLaw L s t).map
        (fun q : Sample => seedConfig A q.1 q.2) := by
    have ha := Auxiliary59.pair_cluster_conditioned_exterior_product L s (t - s) A A 0 0 hA hA
    have hb := Auxiliary59.masked_seed_law L s t hst A A
    have hc := Auxiliary59.double_seed_law L t (t - s) A ∅ (by simp)
    simp only [and_self, Finset.union_idempotent] at ha
    simp only [Finset.union_idempotent, innerSeedEdges_self] at hb
    simp only [Finset.union_empty, seedConfig_empty] at hc
    change μA.map ((fun q : Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges A A) q.1 q.2) ∘
      Prod.map (closeAt A) id) = _
    rw [← Measure.map_map (Auxiliary59.measurable_forcedUnion _)
      ((measurable_closeAt A).prodMap measurable_id)]
    rw [ha, Measure.map_smul _ (Auxiliary59.measurable_forcedUnion _).aemeasurable,
      innerSeedEdges_self, hb, hc]
  have heq : (fun q : Sample => cluster ((fun e => q.1 e || q.2 e)) 0) =ᵐ[μA]
      fun q => cluster (wire q) 0 := by
    filter_upwards [ae_restrict_mem ((measurableSet_cluster_eq 0 A).prod MeasurableSet.univ)] with q hq
    simpa only [wire, Finset.union_idempotent] using
      Auxiliary59.full_cluster_eq_wired q.1 q.2 A A 0 0 0 hq.1 hq.1
  rw [Measure.map_congr heq]
  change μA.map ((fun ω => cluster ω 0) ∘ wire) = _
  rw [← Measure.map_map (Bridge.measurable_cluster 0) hm, hcfg,
    Measure.map_smul _ (Bridge.measurable_cluster 0).aemeasurable,
    Measure.map_map (Bridge.measurable_cluster 0) (Auxiliary59.measurable_seedConfig A)]
  congr 2
  funext q
  simpa only [Function.comp_apply, Auxiliary52.later, seedConfig_empty] using
    (Auxiliary59.merged_eq_cluster A ∅ q.1 q.2 hA).symm

private theorem seed_row_mean (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (p : ℕ) (u : Site) :
    ∫⁻ q, radialRow p (Auxiliary52.later A q) u ∂Auxiliary52.seedLaw L s t =
      ∑' v, displacementWeight p (v - u) * futureJoinProb L s t A v := by
  rw [radialRow_lintegral _ (measurable_later A)]
  refine tsum_congr fun v => congrArg (displacementWeight p (v - u) * ·) ?_
  congr 1
  ext q
  simp [Auxiliary52.later]

private noncomputable def averagedLaterRow (p : ℕ) (q : Sample) : ℝ≥0∞ :=
  open Classical in
  ((cluster q.1 0).encard : ℝ≥0∞)⁻¹ *
    ∑' u : Site, (cluster q.1 0).indicator (radialRow p (cluster ((fun e => q.1 e || q.2 e)) 0)) u

/-- Mass transport moves the uniform earlier-cluster vertex to the origin. -/
private theorem averaged_later_row_mean {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    ∫⁻ q, averagedLaterRow p q ∂coupledLaw L s t =
      ∫⁻ ω, radialRow p (cluster ω 0) 0 ∂percolationMeasure L t := by
  classical
  let T (q : Sample) (u : Site) : ℝ≥0∞ :=
    ((cluster q.1 u).encard : ℝ≥0∞)⁻¹ * radialRow p (cluster ((fun e => q.1 e || q.2 e)) u) u
  have hm (u : Site) : Measurable fun q => T q u :=
    ((Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster u).comp measurable_fst)).inv).mul
      ((radialRow_measurable p u).comp ((Bridge.measurable_cluster u).comp superposed_measurable))
  have hshift (q : Sample) (z u : Site) :
      T (shiftConfig z q.1, shiftConfig z q.2) (u + z) = T q u := by
    simp only [T, superposed_shift, cluster_shiftConfig,
      (add_left_injective z).encard_image, radialRow_shift]
  have hsum (q : Sample) : (∑' u : Site, if u ∈ cluster q.1 0 then T q u else 0) =
      averagedLaterRow p q := by
    rw [averagedLaterRow, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [Set.indicator_apply]
    split_ifs with hu
    · have hle : q.1 ≤ (fun e => q.1 e || q.2 e) := by
        intro e
        cases he : q.1 e <;> simp [he]
      dsimp only [T]
      rw [cluster_eq_of_mem hu, cluster_eq_of_mem (cluster_mono hle 0 hu)]
    · rw [mul_zero]
  have hfin : ∀ᵐ q ∂coupledLaw L s t, ((cluster q.1 0).encard : ℝ≥0∞) ≠ ⊤ :=
    (Measure.quasiMeasurePreserving_fst (ν := percolationMeasure L (t - s))).ae
      (ae_encard_cluster_ne_top hs)
  calc
    _ = ∫⁻ q, ∑' u : Site, if u ∈ cluster q.1 0 then T q u else 0 ∂coupledLaw L s t :=
      lintegral_congr fun q => (hsum q).symm
    _ = ∫⁻ q, ((cluster q.1 0).encard : ℝ≥0∞) * T q 0 ∂coupledLaw L s t :=
      Auxiliary59.reroot_cluster_product L s (t - s) Prod.fst measurable_fst (fun _ _ => rfl) T hm hshift
    _ = ∫⁻ q, radialRow p (cluster ((fun e => q.1 e || q.2 e)) 0) 0 ∂coupledLaw L s t := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with q hq
      dsimp only [T]
      rw [← mul_assoc,
        ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_encard_cluster q.1)).ne' hq,
        one_mul]
    _ = _ := by
      have h := lintegral_map ((radialRow_measurable p 0).comp (Bridge.measurable_cluster 0))
        (μ := coupledLaw L s t) superposed_measurable
      rw [show (coupledLaw L s t).map (fun q : Sample => fun e => q.1 e || q.2 e) = percolationMeasure L t from
        Auxiliary59.superposition_law L s t hst] at h
      exact h.symm

/-- Partition the coupled expectation into the finite earlier-cluster atoms. -/
private theorem seed_lintegral_eq {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    ∫⁻ q, averagedLaterRow p q ∂coupledLaw L s t =
      ∑' A : Finset Site, percolationMeasure L s (atom A) *
        ((A.card : ℝ≥0∞)⁻¹ *
          ∑ u ∈ A, ∑' v, displacementWeight p (v - u) * futureJoinProb L s t A v) := by
  classical
  let μ := coupledLaw L s t
  let E (A : Finset Site) : Set Sample := atom A ×ˢ univ
  have hE (A : Finset Site) : MeasurableSet (E A) :=
    (measurableSet_cluster_eq 0 A).prod MeasurableSet.univ
  have hd : Pairwise (Disjoint on E) := by
    intro A B hAB
    exact Set.disjoint_left.mpr fun q hqA hqB =>
      hAB (Finset.coe_inj.mp (hqA.1.symm.trans hqB.1))
  have hcover : (⋃ A, E A) =ᵐ[μ] (univ : Set Sample) := by
    have hfin : ∀ᵐ q ∂μ, ((cluster q.1 0).encard : ℝ≥0∞) ≠ ⊤ :=
      (Measure.quasiMeasurePreserving_fst (ν := percolationMeasure L (t - s))).ae
        (ae_encard_cluster_ne_top hs)
    filter_upwards [hfin] with q hq
    obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hq)).exists_finset_coe
    exact iff_of_true (Set.mem_iUnion.mpr ⟨A, hA.symm, Set.mem_univ _⟩) (Set.mem_univ _)
  change ∫⁻ q, averagedLaterRow p q ∂μ = _
  rw [← Measure.restrict_univ (μ := μ), ← Measure.restrict_congr_set hcover,
    lintegral_iUnion hE hd]
  refine tsum_congr fun A => ?_
  by_cases hA : (0 : Site) ∈ A
  · let F := fun C : Set Site => (A.card : ℝ≥0∞)⁻¹ * ∑ u ∈ A, radialRow p C u
    have hF : Measurable F :=
      measurable_const.mul (Finset.measurable_sum A fun u _ => radialRow_measurable p u)
    have hpoint : ∀ᵐ q ∂μ.restrict (E A),
        averagedLaterRow p q = F (cluster ((fun e => q.1 e || q.2 e)) 0) := by
      filter_upwards [ae_restrict_mem (hE A)] with q hq
      have he : cluster q.1 0 = (A : Set Site) := hq.1
      simp only [averagedLaterRow, he, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, F]
      rw [← tsum_subtype (A : Set Site) (radialRow p (cluster ((fun e => q.1 e || q.2 e)) 0))]
      exact congrArg ((A.card : ℝ≥0∞)⁻¹ * ·)
        (Finset.tsum_subtype A (radialRow p (cluster ((fun e => q.1 e || q.2 e)) 0)))
    have hseed : (∫⁻ q, F (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t) =
        (A.card : ℝ≥0∞)⁻¹ *
          ∑ u ∈ A, ∑' v, displacementWeight p (v - u) * futureJoinProb L s t A v := by
      have hm (u : Site) : Measurable (fun q : Sample => radialRow p (Auxiliary52.later A q) u) :=
        (radialRow_measurable p u).comp (measurable_later A)
      unfold F
      rw [lintegral_const_mul _ (Finset.measurable_sum A fun u _ => hm u),
        lintegral_finsetSum A fun u _ => hm u]
      simp_rw [seed_row_mean]
    have hfull : Measurable (fun q : Sample => cluster (fun e => q.1 e || q.2 e) 0) :=
      (Bridge.measurable_cluster 0).comp superposed_measurable
    rw [lintegral_congr_ae hpoint, ← lintegral_map hF hfull]
    change (∫⁻ C, F C ∂((coupledLaw L s t).restrict (atom A ×ˢ univ)).map _) = _
    rw [conditioned_later_law L hst A hA, lintegral_smul_measure, smul_eq_mul,
      lintegral_map hF (measurable_later A), hseed]
  · have hnone : atom A = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hω
      exact hA (show (0 : Site) ∈ (A : Set Site) from
        (show cluster ω 0 = (A : Set Site) from hω) ▸ mem_cluster_self ω 0)
    simp [E, hnone]

private theorem later_spatial_mean {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    volumeBiased L s (finLift (seedSpatialMoment L s t p)) =
      ENNReal.ofReal (twoPointMoment L t p) := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hχs : susceptibility L s ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'
  have hχt : susceptibility L t ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
  rw [← origin_row_mean ht p, ← averaged_later_row_mean hst hs,
    seed_lintegral_eq hst hs, volumeBiased,
    lintegral_comp_cluster_eq_tsum hs (fun C =>
      (C.encard : ℝ≥0∞) * finLift (seedSpatialMoment L s t p) C)]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  by_cases hA : A.Nonempty
  · have hc : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
    have hcTop : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp only [seedSpatialMoment, displacementWeight, div_eq_mul_inv, pow_two]
    rw [ENNReal.mul_inv (Or.inl hχt) (Or.inl (susceptibility_lt_top ht).ne),
      ENNReal.mul_inv (Or.inl hc) (Or.inl hcTop)]
    calc
      _ = (susceptibility L s * (susceptibility L s)⁻¹) *
          ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) *
          (percolationMeasure L s (atom A) *
            ((A.card : ℝ≥0∞)⁻¹ *
              ∑ u ∈ A, ∑' v, ENNReal.ofReal (‖latticeEuclid (v - u)‖ ^ p) *
                futureJoinProb L s t A v) * (susceptibility L t)⁻¹) := by
                  dsimp only [atom]
                  ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hχs (susceptibility_lt_top hs).ne,
        ENNReal.mul_inv_cancel hc hcTop, one_mul, one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

-- The slope hypothesis of the transport input is named but not referred to.
set_option linter.unusedVariables false in
/-- **Rerooting identities.** For intensities `βs < βt < β_c` (times `s < t`), with `p_A(v)` the
chance that `v` joins the wired seed `A` by the later time (`futureJoinProb`): `H_0 = D_(s,t)`,
where `D_(s,t)(A) = e^s/(e^t |A|) 𝔼[|A_t| | A_s = A]` and the later cluster `A_t` of the seed is
read under the explicit conditional law of `futureJoinProb`; `Ê_s L_p = M_p(s)` and `Ê_s H_p =
M_p(t)`. -/
theorem spatial_reroot_of_inputs
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
    let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
    let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
    (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
    (∀ f : Set Site → ℝ≥0∞, Measurable f →
      (∀ A : Finset Site, A.Nonempty →
        Ppos βs βt 0 A = 0 ∧
        (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
        ∀ g : Set Site → ℝ≥0∞, Measurable g →
          Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
      (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
        Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
      volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
    (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
      Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
      (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
        ∫ q, f q.1 ∂rootedLaw L βt) ∧
    (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
      MemLp (fun q => f q.1) p (rootedLaw L βt) →
      (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
        Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
          (seedLaw βs βt)) ∧
      eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
        Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
    (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
      let X := fourierMark θ
      let J := fun b : ℝ =>
        (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
          Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
      Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
      (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
          (seedLaw βs b)) ∧
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
        ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
    ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
      (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
      ∀ A : Finset Site, A.Nonempty →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
          (seedLaw βs βt) ∧
        HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
          (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
        let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    {L : ℕ} {βs βt : ℝ≥0} (hst : βs < βt)
    (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      seedSpatialMoment L βs βt 0 A =
        susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
          ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
            ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
    volumeBiased L βs (finLift fun A =>
        ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
      ENNReal.ofReal (twoPointMoment L βs p) ∧
    volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
      ENNReal.ofReal (twoPointMoment L βt p) := by
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt hβ
  refine ⟨?_, earlier_spatial_mean hs p, later_spatial_mean hst.le hβ p⟩
  intro A hA
  by_cases hL : 1 ≤ L
  · obtain ⟨C, _, hC⟩ := h_future_volume_transport 0 (by norm_num)
    simpa only [Pi.one_apply, mul_one] using ((hC L hL βs βt hst.le hβ).1 A hA).symm
  · simpa only [Auxiliary52.posOp, Auxiliary52.mass, Auxiliary52.later, Pi.one_apply, mul_one] using
      (Auxiliary52.posOp_one L βs βt hA).symm

end Z6

end
