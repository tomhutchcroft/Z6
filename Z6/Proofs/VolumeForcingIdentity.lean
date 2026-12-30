module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.MomentGenerator
import Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.VolumeForcingIdentityAux
import Z6.Evolution.GeneratorAux
import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TwoPoint.Translation

/-! # Forcing identity for `F_V` -/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary820
open Auxiliary839 (Site Config cut explored cube moved late joint)
open Auxiliary2965 (size restrictedRate)
universe u
private abbrev BoxVertex (n : ℕ) := ULift.{u} ↥(cube n)
private abbrev boxEquiv (n : ℕ) : BoxVertex.{u} n ≃ ↥(cube n) := Equiv.ulift
private theorem measurable_explored_mem (L : ℕ) (w : Site) :
    MeasurableSet {σ : Config | w ∈ explored L σ 0} := by
  have hE : {σ : Config | w ∈ explored L σ 0} = ⋃ z : Site,
      {σ : Config | w ∈ cluster σ z} ∩
        ({σ : Config | z = 0} ∪ ⋃ a : {a : Site // ∀ i, |(z - a) i| ≤ (L : ℤ)},
          {σ : Config | a.1 ∈ cluster σ 0}) := by
    ext σ
    simp only [explored, Auxiliary839.near, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union, Subtype.exists]
    grind
  rw [hE]
  refine MeasurableSet.iUnion fun z => (Auxiliary2965.measurable_mem z w).inter
    ((show MeasurableSet {σ : Config | z = 0} by by_cases hz : z = 0 <;> simp [hz]).union
      (MeasurableSet.iUnion fun a => Auxiliary2965.measurable_mem 0 a))
private theorem measurable_exploration_tail (L : ℕ) (D : Finset Site) :
    MeasurableSet {σ : Config | ¬ explored L σ 0 ⊆ (D : Set Site)} := by
  have he : {σ : Config | ¬ explored L σ 0 ⊆ (D : Set Site)} =
      ⋃ w : {w : Site // w ∉ D}, {σ : Config | w.1 ∈ explored L σ 0} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Set.subset_def,
      Finset.mem_coe]
    push Not
    tauto
  rw [he]
  exact MeasurableSet.iUnion fun w => measurable_explored_mem L w
private noncomputable def regionalMean (L : ℕ) (r : Set Site → Config → Site → ℝ≥0∞)
    (D : Set Site) (x : Site) (b : ℝ) : ℝ :=
  ∫ ω, (r D (cut D ω) x).toReal ∂percolationMeasure L b.toNNReal
private noncomputable def freeBoxMean (L : ℕ) (r : Set Site → Config → Site → ℝ≥0∞)
    (n : ℕ) (b : ℝ) : ℝ :=
  (∑ x ∈ cube n, regionalMean L r (cube n) x b) / ((cube n).card : ℝ)
private theorem measurable_cut_row (r : Set Site → Config → Site → ℝ≥0∞)
    (D : Finset Site) (x : Site) : Measurable fun ω => r D (cut D ω) x :=
  (Auxiliary839.measurable_cut_eval D (fun ω _ => r D ω x)).comp
    (measurable_id.prodMk (measurable_const (a := (fun _ : Bond => false))))
private theorem regional_recenter (L : ℕ) (r : Set Site → Config → Site → ℝ≥0∞)
    (hr : ∀ z D ω x, r (moved z D) (shiftConfig z ω) (x + z) = r D ω x)
    (b : ℝ) (D : Finset Site) (x : Site) :
    regionalMean L r D x b = regionalMean L r (D.image (· - x)) 0 b := by
  let S : Set Site := D.image (· - x)
  have hD : moved x S = (D : Set Site) := by
    change (· + x) '' (↑(D.image (· - x)) : Set Site) = _
    rw [Finset.coe_image, Set.image_image]
    simp
  unfold regionalMean
  conv_lhs =>
    rw [← (measurePreserving_shiftConfig L b.toNNReal x).map_eq,
      (shiftConfig x).measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← hD, Auxiliary839.cut_shift]
  exact congrArg ENNReal.toReal (by simpa only [zero_add] using hr x S (cut S ω) 0)

/-- Uniform transfer of a rooted box observable with a local exploration and an integrable envelope at
the upper endpoint of the subcritical interval. -/
private theorem volume_box_average_transfer {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (hface : ∀ R : ℕ, Tendsto (fun n : ℕ =>
      (((cube n).filter fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
        ((cube n).card : ℝ)) atTop (𝓝 0))
    (r : Set Site → Config → Site → ℝ≥0∞) (env : Config → ℝ≥0∞) (henvm : Measurable env)
    (henv : ∫⁻ σ, env σ ∂percolationMeasure L c < ⊤)
    (hbnd : ∀ D : Set Site, ∀ ω σ, ω ≤ σ → (∀ z, (cluster σ z).Finite) →
      r D (cut D ω) 0 ≤ env σ)
    (hloc : ∀ ω σ, ω ≤ σ → (∀ z, (cluster σ z).Finite) → ∀ D : Finset Site,
      explored L σ 0 ⊆ (D : Set Site) → r D (cut D ω) 0 = r univ (cut univ ω) 0)
    (hshift : ∀ z D ω x, r (moved z D) (shiftConfig z ω) (x+z) = r D ω x) :
    TendstoUniformlyOn (freeBoxMean L r) (regionalMean L r univ 0) atTop (Icc 0 (c : ℝ)) := by
  classical
  let μ := percolationMeasure L c
  let g (σ : Config) := (env σ).toReal
  have hg : 0 ≤ g := fun _ => ENNReal.toReal_nonneg
  have hgi : Integrable g μ := integrable_toReal_of_lintegral_ne_top henvm.aemeasurable henv.ne
  let B (D : Finset Site) : Set Config := {σ | ¬ explored L σ 0 ⊆ (D : Set Site)}
  let E (D : Finset Site) := ∫ σ in B D, g σ ∂μ
  have hmeas (D : Finset Site) : MeasurableSet (B D) := measurable_exploration_tail L D
  have hE (D : Finset Site) : 0 ≤ E D := integral_nonneg hg
  have hEdom (D : Finset Site) : E D ≤ ∫ σ, g σ ∂μ :=
    setIntegral_le_integral hgi (Eventually.of_forall hg)
  have hlim : Tendsto E atTop (𝓝 0) := by
    have hE' (D) : E D = ∫ σ, (B D).indicator g σ ∂μ := (integral_indicator (hmeas D)).symm
    rw [show E = _ from funext hE', ← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hgi ?_
    · exact Eventually.of_forall fun D => hgi.aestronglyMeasurable.indicator (hmeas D)
    · refine Eventually.of_forall fun D => Eventually.of_forall fun σ => ?_
      rw [Set.indicator_apply]
      split_ifs
      · exact (Real.norm_eq_abs _).trans (abs_of_nonneg (hg σ)) |>.le
      · rw [norm_zero]; exact ENNReal.toReal_nonneg
    · filter_upwards [Auxiliary2965.ae_finite_clusters hc] with σ hσ
      let U := (Auxiliary839.explored_finite L σ 0 hσ).toFinset
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop U] with D hD
      apply (Set.indicator_of_notMem ?_ _).symm
      exact not_not_intro fun z hz => hD ((Auxiliary839.explored_finite L σ 0 hσ).mem_toFinset.mpr hz)
  have hav := Auxiliary839.box_mean_transfer L E 0 (∫ σ, g σ ∂μ) hlim
    (fun D => by rw [sub_zero, abs_of_nonneg (hE D)]; exact hEdom D) hface
  have hdiff (D : Finset Site) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) c) :
      |regionalMean L r D 0 b - regionalMean L r univ 0 b| ≤ E D := by
    let y := b.toNNReal
    have hyc : y ≤ c := by exact_mod_cast (Real.coe_toNNReal b hb.1 ▸ hb.2)
    let ν := joint L y c
    have hlate : MeasurePreserving late ν μ :=
      ⟨Auxiliary243.measurable_late, Auxiliary59.superposition_law L y c hyc⟩
    have hfst : MeasurePreserving Prod.fst ν (percolationMeasure L y) :=
      measurePreserving_fst
    have hfin := hlate.quasiMeasurePreserving.ae
      ((Auxiliary2965.ae_finite_clusters hc).and (ae_lt_top henvm henv.ne))
    have hrootm (S : Finset Site) :
        AEMeasurable (fun ω => (r S (cut S ω) 0).toReal) (percolationMeasure L y) :=
      (measurable_cut_row r S 0).ennreal_toReal.aemeasurable
    have hfullm : AEMeasurable (fun ω => (r univ (cut univ ω) 0).toReal)
        (percolationMeasure L y) := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => hrootm (cube n)) ?_
      filter_upwards [Auxiliary2965.ae_finite_clusters ((ENNReal.coe_le_coe.mpr hyc).trans_lt hc)] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [Auxiliary818.eventually_subset_boxSites (Auxiliary839.explored_finite L ω 0 hω)] with n hn
      exact congrArg ENNReal.toReal (hloc ω ω le_rfl hω _ hn).symm
    let R (S : Set Site) (p : Auxiliary839.ClockPair) := (r S (cut S p.1) 0).toReal
    have hbase : Integrable (g ∘ late) ν := hlate.integrable_comp_of_integrable hgi
    have hle (p : Auxiliary839.ClockPair) : p.1 ≤ late p := fun e => by
      dsimp only [late]
      cases p.1 e <;> simp
    have hr (S : Set Site) (hS : AEMeasurable (fun ω => (r S (cut S ω) 0).toReal)
        (percolationMeasure L y)) : Integrable (R S) ν := hbase.mono'
      (hS.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving).aestronglyMeasurable (hfin.mono fun p hp => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hp.2.ne (hbnd S _ _ (hle p) hp.1))
    have he (S : Set Site) (hS : AEMeasurable (fun ω => (r S (cut S ω) 0).toReal)
        (percolationMeasure L y)) : regionalMean L r S 0 b = ∫ p, R S p ∂ν := by
      unfold regionalMean
      exact hfst.map_eq ▸ (integral_map hfst.measurable.aemeasurable
        (hfst.map_eq.symm ▸ hS).aestronglyMeasurable)
    rw [he D (hrootm D), he univ hfullm, ← integral_sub' (hr D (hrootm D)) (hr univ hfullm)]
    have htail : E D = ∫ p, (B D).indicator g (late p) ∂ν := by
      rw [show E D = ∫ σ in B D, g σ ∂μ from rfl, ← integral_indicator (hmeas D)]
      exact hlate.map_eq ▸ integral_map hlate.measurable.aemeasurable
        (hlate.map_eq.symm ▸ hgi.aestronglyMeasurable.indicator (hmeas D))
    rw [htail]
    apply abs_integral_le_integral_abs.trans
    refine integral_mono_ae ((hr D (hrootm D)).sub (hr univ hfullm)).abs
      (hlate.integrable_comp_of_integrable (hgi.indicator (hmeas D))) ?_
    filter_upwards [hfin] with p hp
    by_cases hD : explored L (late p) 0 ⊆ (D : Set Site)
    · have heq := hloc p.1 (late p) (hle p) hp.1 D hD
      simp [R, heq, B, hD]
    · rw [Set.indicator_of_mem (show late p ∈ B D from hD)]
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans
            (ENNReal.toReal_mono hp.2.ne (hbnd D _ _ (hle p) hp.1)),
          (sub_le_self _ ENNReal.toReal_nonneg).trans
            (ENNReal.toReal_mono hp.2.ne (hbnd univ _ _ (hle p) hp.1))⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hav.eventually (gt_mem_nhds hε)] with n hn b hb
  have hcard : (0 : ℝ) < (cube n).card := by
    exact_mod_cast (Finset.card_pos.mpr (show (cube n).Nonempty from ⟨0, Auxiliary818.zero_boxSites n⟩))
  have hn' : |freeBoxMean L r n b - regionalMean L r univ 0 b| ≤
      (∑ x ∈ cube n, E ((cube n).image (· - x))) / ((cube n).card : ℝ) := by
    have heq : freeBoxMean L r n b - regionalMean L r univ 0 b =
        (∑ x ∈ cube n, (regionalMean L r (cube n) x b - regionalMean L r univ 0 b)) /
          ((cube n).card : ℝ) := by
      rw [freeBoxMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hcard.ne']
    rw [heq, abs_div, abs_of_nonneg hcard.le]
    apply div_le_div_of_nonneg_right _ hcard.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [regional_recenter L r hshift b (cube n) x]
    exact hdiff _ hb
  rw [dist_comm, Real.dist_eq]
  exact hn'.trans_lt hn
private theorem moment_finite_of_tail {L : ℕ} {b c : ℝ≥0} (hbc : b ≤ c) (k : ℕ)
    (htail : Tendsto (fun M : ℕ => ⨆ (b : ℝ≥0) (_ : b ≤ c),
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ Auxiliary2965.size (cluster ω 0) ^ k},
        Auxiliary2965.size (cluster ω 0) ^ k ∂percolationMeasure L b) atTop (𝓝 0)) :
    volumeMoment L b k < ⊤ := by
  obtain ⟨M, hM⟩ := (htail.eventually_lt_const (show (0 : ℝ≥0∞) < ⊤ by simp)).exists
  let s := {ω : Config | (M : ℝ≥0∞) ≤ Auxiliary2965.size (cluster ω 0) ^ k}
  let μ := percolationMeasure L b
  have hs : MeasurableSet s := measurableSet_le measurable_const ((Auxiliary2965.measurable_size 0).pow_const k)
  have h₁ : ∫⁻ ω in s, Auxiliary2965.size (cluster ω 0) ^ k ∂μ < ⊤ := by
    apply lt_of_le_of_lt _ hM
    apply le_iSup_of_le b
    exact le_iSup (fun _ : b ≤ c => ∫⁻ ω in s, Auxiliary2965.size (cluster ω 0) ^ k ∂μ) hbc
  have h₂ : ∫⁻ ω in sᶜ, Auxiliary2965.size (cluster ω 0) ^ k ∂μ ≤ M := by
    calc
      _ ≤ ∫⁻ _ in sᶜ, (M : ℝ≥0∞) ∂μ := lintegral_mono_ae <|
        (ae_restrict_mem hs.compl).mono fun ω hω => (lt_of_not_ge hω).le
      _ ≤ M := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_of_le_one_right' (prob_le_one)
  rw [volumeMoment, ← lintegral_add_compl (fun ω => Auxiliary2965.size (cluster ω 0) ^ k) hs]
  exact ENNReal.add_lt_top.mpr ⟨h₁, h₂.trans_lt (ENNReal.natCast_lt_top _)⟩
private noncomputable def volumeEnvelope (L : ℕ) (σ : Config) : ℝ≥0∞ :=
  2 * ((cube L).card : ℝ≥0∞)^5 * Auxiliary839.nearMoment L σ
private theorem volume_transfer {L : ℕ} {c : ℝ≥0} (hL : 1 ≤ L)
    (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (hface : ∀ R : ℕ, Tendsto (fun n : ℕ =>
      (((cube n).filter fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
        ((cube n).card : ℝ)) atTop (𝓝 0)) :
    let U (r) := TendstoUniformlyOn (freeBoxMean L r) (regionalMean L r univ 0) atTop (Icc 0 (c : ℝ))
    U squareRow ∧ (∀ k ≤ 1, U (contactRow L k)) ∧ U (pathRow L) := by
  let E := volumeEnvelope L
  have he : Measurable E := (Auxiliary839.nearMoment_meas L).const_mul _
  have hE : ∫⁻ σ, E σ ∂percolationMeasure L c < ⊤ := by
    dsimp only [E, volumeEnvelope]
    rw [lintegral_const_mul _ (Auxiliary839.nearMoment_meas L)]
    exact ENNReal.mul_lt_top (by finiteness) (Auxiliary839.nearMoment_fin hc)
  have hb (D : Set Site) (ω σ : Config) (hω : ω ≤ σ) (hσ : ∀ x, (cluster σ x).Finite) :
      let B (r) := r D (cut D ω) (0 : Site) ≤ E σ
      B squareRow ∧ (∀ k ≤ 1, B (contactRow L k)) ∧ B (pathRow L) := by
    intro B
    have h := volume_rows_bound hL D ((Auxiliary839.cut_le D ω).trans hω)
    have hb := Auxiliary839.explored_card (L := L) hσ
    have hle : size (explored L σ 0)^5 ≤ E σ := hb.trans (by
      dsimp only [E, volumeEnvelope]
      rw [mul_assoc]
      exact le_mul_of_one_le_left' (by norm_num))
    exact ⟨h.1.trans hle, fun k hk => (h.2.1 k hk).trans hle,
      h.2.2.trans (by dsimp only [E, volumeEnvelope]; rw [mul_assoc]; gcongr)⟩
  have hcut_univ (ω : Config) : cut univ ω = ω := by funext e; simp [cut]
  have hsize (z : Site) (A : Set Site) : size (moved z A) = size A :=
    congrArg ENat.toENNReal ((add_left_injective z).encard_image A)
  have hrate (z : Site) (A B : Set Site) : mergeRate L (moved z A) (moved z B) = mergeRate L A B :=
    Auxiliary45.mergeRate_shift L A B z
  refine ⟨volume_box_average_transfer hc hface squareRow E he hE
      (fun D ω σ hω hσ => (hb D ω σ hω hσ).1) ?_ ?_,
    fun k hk => volume_box_average_transfer hc hface (contactRow L k) E he hE
      (fun D ω σ hω hσ => (hb D ω σ hω hσ).2.1 k hk) ?_ ?_,
    volume_box_average_transfer hc hface (pathRow L) E he hE
      (fun D ω σ hω hσ => (hb D ω σ hω hσ).2.2) ?_ ?_⟩
  · intro ω σ hω _ D hD
    simp only [squareRow, hcut_univ, Auxiliary839.cluster_cut _ _ _
      ((Auxiliary839.root_subset_explored L ω 0).trans ((Auxiliary839.explored_mono L hω 0).trans hD))]
  · intro z D ω x
    simp only [squareRow, Auxiliary2965.size_shift]
  · intro ω σ hω hσ D hD
    simp only [hcut_univ, contactRow]
    apply Auxiliary839.pair_local L ω ω le_rfl 0 ((hσ 0).subset (cluster_mono hω 0)) _
      ((Auxiliary839.explored_mono L hω 0).trans hD)
    · intro _ A B h
      simp [h]
    · intros; rfl
  · intro z D ω x
    unfold contactRow
    apply Auxiliary839.pair_shift z x D ω ω
    intro A B
    simp only [hrate, hsize]
  · intro ω σ hω hσ D hD
    simp only [hcut_univ, pathRow]
    apply Auxiliary839.three_local L ω ω le_rfl 0 ((hσ 0).subset (cluster_mono hω 0)) _
      ((Auxiliary839.explored_mono L hω 0).trans hD)
    · rintro _ A B C (h | h) <;> simp [h]
    · intros; rfl
  · intro z D ω x
    unfold pathRow
    apply Auxiliary839.three_shift z x D ω ω
    intro A B C
    simp only [hrate, hsize]

private theorem volume_second_derivative_transfer {L : ℕ} {c β : ℝ≥0} (hL : 1 ≤ L)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (hβc : β < c)
    (hface : ∀ R : ℕ, Tendsto (fun n : ℕ =>
      (((cube n).filter fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
        ((cube n).card : ℝ)) atTop (𝓝 0))
    (hm : ∀ b ≤ c, volumeMoment L b 2 < ⊤)
    (hgen : ∀ n (f : Finset (Finset (BoxVertex.{u} n)) → ℝ) t, 0 ≤ t →
      let J := restrictedRate L (boxEquiv n)
      HasDerivAt (finiteExpectation J f) (finiteExpectation J (finiteGenerator J f) t) t) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    HasDerivWithinAt (derivWithin m₂ (Ici 0))
      (6 * regionalMean L (pathRow L) univ 0 β - 3 * regionalMean L (contactRow L 1) univ 0 β)
      (Ici 0) β := by
  intro m₂
  let F := freeBoxMean L squareRow
  let G n b := 3 * freeBoxMean L (contactRow L 0) n b
  let H n b := 6 * freeBoxMean L (pathRow L) n b - 3 * freeBoxMean L (contactRow L 1) n b
  let g b := 3 * regionalMean L (contactRow L 0) univ 0 b
  let h b := 6 * regionalMean L (pathRow L) univ 0 b - 3 * regionalMean L (contactRow L 1) univ 0 b
  let J n := restrictedRate L (boxEquiv.{u} n)
  let A n := (cube n).card
  let K n (f : Finset (Finset (BoxVertex.{u} n)) → ℝ) t := finiteExpectation (J n) f t / (A n : ℝ)
  let W n (π : Finset (Finset (BoxVertex.{u} n))) :=
    6 * (∑ C ∈ π, middleRow (J n) π C) - 3 * (∑ C ∈ π, repeatedRow (J n) π C)
  have hbox (n : ℕ) (t : ℝ) :
      F n t = K n sumCubes t.toNNReal ∧
      G n t = 3 * K n (pairSum (J n)) t.toNNReal ∧ H n t = K n (W n) t.toNNReal := by
    obtain ⟨h₀, h₁, h₂⟩ := finite_box_scores L (boxEquiv.{u} n) t.toNNReal
    refine ⟨congrArg (· / (A n : ℝ)) h₀, ?_, ?_⟩
    · unfold G freeBoxMean regionalMean K
      rw [h₁ 0]
      simp_rw [contactBlock_one]
      rfl
    · unfold H freeBoxMean regionalMean
      rw [h₁ 1, h₂]
      simp only [K, W, J, A, finiteExpectation_linear, sub_div, mul_div_assoc, contactBlock, repeatedRow]
  have hC (n : ℕ) (f : Finset (Finset (BoxVertex.{u} n)) → ℝ) :
      Continuous (fun t : ℝ => K n f t.toNNReal) :=
    ((finiteExpectation_continuous (J n) f).div_const (A n : ℝ)).comp continuous_real_toNNReal.subtype_val
  have hcG (n) : Continuous (G n) := (continuous_const.mul (hC n _)).congr fun t => (hbox n t).2.1.symm
  have hcH (n) : Continuous (H n) := (hC n _).congr fun t => (hbox n t).2.2.symm
  have hd (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (F n) (G n t) (Ici 0) t ∧ HasDerivWithinAt (G n) (H n t) (Ici 0) t := by
    obtain ⟨h₀, h₁⟩ := finite_volume_derivatives (J n) (hgen n) ht
    refine ⟨?_, ?_⟩
    · apply ((h₀.div_const (A n : ℝ)).hasDerivWithinAt.congr_deriv ?_).congr_of_mem _ ht
      · rw [(hbox n t).2.1, Real.coe_toNNReal t ht]; dsimp only [K]; ring
      · intro b hb; simpa only [K, Real.coe_toNNReal b hb] using (hbox n b).1
    · apply ((h₁.div_const (A n : ℝ)).hasDerivWithinAt.congr_deriv ?_).congr_of_mem _ ht
      · rw [(hbox n t).2.2, Real.coe_toNNReal t ht]
      · intro b hb; rw [(hbox n b).2.1, Real.coe_toNNReal b hb]; dsimp only [K]; ring
  let S := Icc (0 : ℝ) (c : ℝ)
  obtain ⟨hF, hG, hH⟩ := volume_transfer hL hc hface
  have hFu : TendstoUniformlyOn F m₂ atTop S := hF.congr_right fun b hb => by
    have hb' : b.toNNReal ≤ c := by exact_mod_cast (Real.coe_toNNReal b hb.1 ▸ hb.2)
    have hmeas := (Auxiliary2965.measurable_size 0).pow_const 2
    rw [regionalMean, show cut univ = id by funext ω e; simp [cut]]
    exact integral_toReal (μ := percolationMeasure L b.toNNReal)
        hmeas.aemeasurable (ae_lt_top hmeas (hm b.toNNReal hb').ne)
  have hGu : TendstoUniformlyOn G g atTop S :=
    (@Real.uniformContinuous_const_mul 3).comp_tendstoUniformlyOn (hG 0 (by decide))
  have hHu : TendstoUniformlyOn H h atTop S :=
    ((@Real.uniformContinuous_const_mul 6).comp_tendstoUniformlyOn hH).sub
      ((@Real.uniformContinuous_const_mul 3).comp_tendstoUniformlyOn (hG 1 le_rfl))
  have hβc' : (β : ℝ) < c := hβc
  have clamp (b : ℝ) : (max b 0).toNNReal = b.toNNReal := by
    rcases le_total 0 b with hb|hb
    · rw [max_eq_left hb]
    · rw [max_eq_right hb, Real.toNNReal_of_nonpos hb, Real.toNNReal_zero]
  have hg := Auxiliary818.hasDerivWithinAt_of_flux_limit g h G H β.coe_nonneg hβc' hcH
    (fun n b hb => (hd n b hb).2) hHu (fun b hb => hGu.tendsto_at hb)
    (fun b => by simp only [h, regionalMean, clamp])
  have he : derivWithin m₂ (Ici 0) =ᶠ[𝓝[Ici 0] (β : ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hβc')] with b hb hbc
    exact (Auxiliary818.hasDerivWithinAt_of_flux_limit m₂ g F G hb hbc hcG
      (fun n t ht => (hd n t ht).1) hGu (fun t ht => hFu.tendsto_at ht)
      (fun t => by simp only [g, regionalMean, clamp])).derivWithin
      (uniqueDiffOn_Ici _ _ hb)
  exact hg.congr_of_eventuallyEq he (he.self_of_nhdsWithin β.coe_nonneg)
private theorem lossP2_row {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : lossP2 L β < ⊤) : regionalMean L (contactRow L 1) univ 0 β = (lossP2 L β).toReal := by
  have hu : cut univ = id := by funext ω e; simp [cut]
  have hh := (Auxiliary45.aemeasurable_pair_row hβ (fun A B =>
    size A ^ 2 * size B * mergeRate L A B ^ 2)).div (Auxiliary2965.measurable_size 0).aemeasurable
  unfold regionalMean lossP2 rootBracket at *
  rw [Real.toNNReal_coe, hu]
  refine Eq.trans ?_ (integral_toReal hh (ae_lt_top' hh hf.ne))
  apply integral_congr_ae
  filter_upwards with ω
  simp only [id_eq, contactRow, Auxiliary839.pairSum, Nat.reduceAdd]
  congr 2
  let e : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0 ∧ B ⊆ univ} ≃
      {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0} :=
    Equiv.subtypeEquivRight fun B => by simp
  rw [← e.tsum_eq]
  exact tsum_congr fun B => mul_comm _ _
private noncomputable def exteriorPath (L : ℕ) (A : Finset Site) (ω : Config) : ℝ≥0∞ :=
  ((A.card : ℝ≥0∞) * exteriorPair L A 1 1 ω + exteriorPair L A 1 2 ω) / A.card
private theorem pathRow_on_cluster (L : ℕ) (A : Finset Site) (ω : Config)
    (hA : cluster ω 0 = (A : Set Site)) : pathRow L univ ω 0 = exteriorPath L A ω := by
  classical
  have hC := Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA
  have hsum (P : Set Site → Prop) (f : Set Site → ℝ≥0∞) :
      (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ ↑A ∧ P B}, f B) =
        ∑' B : clustersOff A ω, if P B.1 then f B else 0 := by
    refine (tsum_subtype {B : Set Site | B ∈ clusters ω ∧ B ≠ ↑A ∧ P B} f).trans
      (Eq.trans ?_ (tsum_subtype (clustersOff A ω) (fun B => if P B then f B else 0)).symm)
    exact tsum_congr fun B => by
      simp only [Set.indicator_apply, hC, Set.mem_ofPred_eq]
      split_ifs <;> simp_all
  unfold pathRow Auxiliary839.threeSum exteriorPath
  rw [hA]
  simp only [show size (A : Set Site) = (A.card : ℝ≥0∞) by simp [Auxiliary2965.size]]
  congr 1
  rw [hsum (· ⊆ univ) (fun B => ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ ↑A ∧ C ≠ B ∧ C ⊆ univ},
    mergeRate L A B * mergeRate L A C * (A.card * size B * size C + size B * size C^2))]
  simp only [Set.subset_univ, ite_true]
  rw [← exteriorPair_clusters, ← exteriorPair_clusters, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun B => ?_
  rw [hsum (fun C => C ≠ B.1 ∧ C ⊆ univ) (fun C =>
    mergeRate L A B * mergeRate L A C * (A.card * size B * size C + size B * size C^2)),
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun C => ?_
  simp only [Set.subset_univ, and_true]
  by_cases h : B.1 = C.1
  · simp [h]
  · simp [h, Ne.symm h]; ring

private theorem pathRow_conditioned {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset Site) (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          percolationMeasure L β (closeAt A ⁻¹' E)) :
    let μ := percolationMeasure L β
    let D (A : Finset Site) := ∫⁻ ω, exteriorPath L A ω ∂μ
    regionalMean L (pathRow L) univ 0 β = (∫ ω, (finLift D (cluster ω 0)).toReal ∂μ) ∧
      Integrable (fun ω => (finLift D (cluster ω 0)).toReal) μ := by
  intro μ D
  have hp (A) : Measurable (exteriorPath L A) :=
    (((exteriorPair_measurable L A 1 1).const_mul _).add (exteriorPair_measurable L A 1 2)).div_const _
  have heq : (fun ω => pathRow L univ ω 0) =ᵐ[μ]
      fun ω => finLift (fun A => exteriorPath L A ω) (cluster ω 0) := by
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    simpa only [finLift, hω 0, dite_true] using pathRow_on_cluster L (hω 0).toFinset ω (by simp)
  have hmeas : AEMeasurable (fun ω => pathRow L univ ω 0) μ :=
    (aemeasurable_comp_cluster hβ (fun A => by simpa only [finLift_coe] using hp A)).congr heq.symm
  have hfin : ∫⁻ ω, pathRow L univ ω 0 ∂μ < ⊤ := by
    refine (lintegral_mono_ae (g := volumeEnvelope L) ((Auxiliary2965.ae_finite_clusters hβ).mono fun ω hω =>
      (volume_rows_bound hL univ (le_rfl : ω ≤ ω)).2.2.trans ?_)).trans_lt ?_
    · dsimp only [volumeEnvelope]
      rw [mul_assoc]
      gcongr
      exact Auxiliary839.explored_card hω
    · unfold volumeEnvelope
      rw [lintegral_const_mul _ (Auxiliary839.nearMoment_meas L)]
      exact ENNReal.mul_lt_top (by finiteness) (Auxiliary839.nearMoment_fin hβ)
  have hI : (∫⁻ ω, pathRow L univ ω 0 ∂μ) = ∫⁻ ω, finLift D (cluster ω 0) ∂μ := by
    rw [lintegral_congr_ae (heq.trans (ae_eq_tsum_indicator_cluster hβ
      (fun ω => finLift fun A => exteriorPath L A ω))), lintegral_comp_cluster_eq_tsum hβ]
    simp only [finLift_coe]
    rw [lintegral_tsum (fun A => ((hp A).indicator (measurableSet_cluster_eq 0 A)).aemeasurable)]
    refine tsum_congr fun A => ?_
    have hinv (ω) : exteriorPath L A (closeAt A ω) = exteriorPath L A ω := by
      simp only [exteriorPath, exteriorPair_closeAt]
    have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0 (hcond A) _ (hp A)
    simp only [hinv] at h
    rw [mul_comm]
    exact (lintegral_congr fun ω => by simp only [Set.indicator_apply]; split_ifs <;> simp).trans h
  have hu : cut univ = id := by funext ω e; simp [cut]
  have hm := aemeasurable_comp_cluster' hβ (finLift D)
  refine ⟨?_, integrable_toReal_of_lintegral_ne_top hm (hI ▸ hfin.ne)⟩
  rw [regionalMean, Real.toNNReal_coe, hu]
  exact (integral_toReal hmeas (ae_lt_top' hmeas hfin.ne)).trans
    ((congrArg ENNReal.toReal hI).trans (integral_toReal hm (ae_lt_top' hm (hI ▸ hfin.ne))).symm)
private theorem exteriorPath_mean {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∫⁻ ω, exteriorPath L A ω ∂percolationMeasure L β).toReal =
      ((A.card : ℝ) * ((attachMoment L β A 1).toReal^2 - boundaryDeficit L β A 1 1) +
        ((attachMoment L β A 1).toReal * (attachMoment L β A 2).toReal -
          boundaryDeficit L β A 1 2)) / A.card := by
  have h11 := exteriorPair_expectation hL hβ A (k := 1) (l := 1) le_rfl le_rfl
  have h12 := exteriorPair_expectation hL hβ A (k := 1) (l := 2) le_rfl (by decide)
  have hm := (exteriorPair_measurable L A 1 1).const_mul (A.card : ℝ≥0∞)
  unfold exteriorPath
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (hm.fun_add (exteriorPair_measurable L A 1 2)), lintegral_add_left hm,
    lintegral_const_mul _ (exteriorPair_measurable L A 1 1), ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h11.1.ne) h12.1.ne,
    ENNReal.toReal_mul, h11.2, h12.2, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring
end Z6.Auxiliary820
namespace Z6
open Auxiliary820
private theorem secondBiasedMean_integral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Finset (Fin 6 → ℤ) → ℝ) :
    secondBiasedMean L β g =
      (∫ ω, Auxiliary818.aReal ω ^ 2 * finLift g (cluster ω 0) ∂percolationMeasure L β) /
        (volumeMoment L β 2).toReal := by
  unfold secondBiasedMean clusterAverageReal
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have ha : Auxiliary818.aReal ω ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(zero_lt_one.trans_le (one_le_encard_cluster ω)).ne', hω⟩
  change Auxiliary818.aReal ω ^ 3 * _ / Auxiliary818.aReal ω = _
  field_simp
private noncomputable def attachmentProducts (L : ℕ) (β : ℝ≥0) : ℝ :=
  clusterAverageReal L β (finLift fun A =>
    (A.card : ℝ) * (attachMoment L β A 1).toReal ^ 2 +
      (attachMoment L β A 1).toReal * (attachMoment L β A 2).toReal)
private noncomputable def markedDeficit (L : ℕ) (β : ℝ≥0) : ℝ :=
  clusterAverageReal L β (finLift fun A =>
    (A.card : ℝ) * boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)
private theorem attachRate_abs_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (k : ℕ)
    (A : Finset (Fin 6 → ℤ)) : |attachRate L β k A| ≤ (flowG L β)⁻¹ := by
  rw [abs_of_nonneg (Auxiliary818.attachRate_nonneg hβ k A), attachRate]
  let m := (volumeMoment L β k).toReal
  by_cases hz : (A.card : ℝ) * m = 0
  · rw [mul_assoc, hz, mul_zero, div_zero]
    exact inv_nonneg.mpr hG.le
  have hm : 0 < (A.card : ℝ) * m := lt_of_le_of_ne (by dsimp [m]; positivity) (Ne.symm hz)
  rw [mul_assoc]
  change (attachMoment L β A k).toReal / (flowG L β * ((A.card : ℝ) * m)) ≤ _
  apply (div_le_iff₀ (mul_pos hG hm)).mpr
  rw [← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]
  simpa only [m, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (volumeMoment_lt_top hβ k).ne)
      (Auxiliary49.attachMoment_le hL β A k)
private theorem attachmentProducts_normalized {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm₁ : secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3)
    (hm₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    (hm₃ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    attachmentProducts L β / (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β) =
      secondBiasedVar L β (attachRate L β 1) +
      vbCov L β (attachRate L β 1) (attachRate L β 2) +
      2 + vRate L β + vRate L β ^ 2 / 9 := by
  let μ := percolationMeasure L β
  let F := attachRate L β 1
  let G := attachRate L β 2
  let v := 1 + vRate L β / 3
  let m := (volumeMoment L β 2).toReal
  let χ := chiReal L β
  let g := flowG L β
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hg : 0 < g := Auxiliary818.flowG_pos_of_normalization hβ hm₃
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hm : m = χ * zetaReal L β := by
    dsimp only [m, χ]
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
  have hm0 : 0 < m := hm.symm ▸ mul_pos hχ hζ
  let W (k : ℕ) (H : Finset (Fin 6 → ℤ) → ℝ) (ω : Bond → Bool) :=
    Auxiliary818.aReal ω ^ k * finLift H (cluster ω 0)
  have hf := attachRate_abs_le hL hβ hg 1
  have hG := attachRate_abs_le hL hβ hg 2
  have hF2 : Integrable (W 2 (fun A => F A * F A)) μ :=
    integrable_weighted_finLift hβ 2 _ (fun A => by
      rw [abs_mul]
      exact mul_le_mul (hf A) (hf A) (abs_nonneg _) (inv_nonneg.mpr hg.le))
  have hFG : Integrable (W 1 (fun A => F A * G A)) μ :=
    integrable_weighted_finLift hβ 1 _ (fun A => by
      rw [abs_mul]
      exact mul_le_mul (hf A) (hG A) (abs_nonneg _) (inv_nonneg.mpr hg.le))
  have h1 : (∫ ω, W 2 F ω ∂μ) = v * m := by
    rw [secondBiasedMean_integral hβ] at hm₁
    exact (div_eq_iff hm0.ne').mp hm₁
  have h2 : (∫ ω, W 1 G ω ∂μ) = v * χ := by
    unfold volumeBiasedReal at hm₂
    simpa only [W, μ, G, Auxiliary818.aReal, pow_one] using (div_eq_iff hχ.ne').mp hm₂
  have h3 : (∫ ω, W 1 F ω ∂μ) = χ := by
    unfold volumeBiasedReal at hm₃
    simpa only [W, μ, F, Auxiliary818.aReal, pow_one, one_mul] using (div_eq_iff hχ.ne').mp hm₃
  have hvar : secondBiasedVar L β F = (∫ ω, W 2 (fun A => F A * F A) ω ∂μ) / m - v ^ 2 := by
    rw [secondBiasedVar, hm₁, secondBiasedMean_integral hβ]
    simp only [pow_two (F _ - _)]
    rw [centered_weighted_integral hβ 2 F F hf hf v v, h1]
    change (_ - v * (v * m) - v * (v * m) + v * v * m) / m = _
    field_simp
    ring
  have hcov : vbCov L β F G = (∫ ω, W 1 (fun A => F A * G A) ω ∂μ) / χ - v := by
    rw [vbCov, hm₃, hm₂, volumeBiasedReal]
    change (∫ ω, Auxiliary818.aReal ω * finLift (fun A => (F A - 1) * (G A - v))
      (cluster ω 0) ∂μ) / χ = _
    rw [show (fun ω => Auxiliary818.aReal ω * finLift (fun A => (F A - 1) * (G A - v)) (cluster ω 0)) =
        W 1 (fun A => (F A - 1) * (G A - v)) by funext ω; simp only [W, pow_one]]
    rw [show (∫ ω, W 1 (fun A => (F A - 1) * (G A - v)) ω ∂μ) =
        (∫ ω, W 1 (fun A => F A * G A) ω ∂μ) - v * χ - 1 * (v * χ) + 1 * v * χ by
      rw [centered_weighted_integral hβ 1 F G hf hG 1 v, h2, h3, volumeMoment_one, ← chiReal_coe]]
    field_simp
    ring
  have hraw : attachmentProducts L β =
      g ^ 2 * χ ^ 2 * (∫ ω, W 2 (fun A => F A * F A) ω ∂μ) +
        g ^ 2 * χ * m * (∫ ω, W 1 (fun A => F A * G A) ω ∂μ) := by
    rw [attachmentProducts, clusterAverageReal]
    calc
      (∫ ω, finLift (fun A => (A.card : ℝ) * (attachMoment L β A 1).toReal ^ 2 +
          (attachMoment L β A 1).toReal * (attachMoment L β A 2).toReal) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal ∂μ) =
          ∫ ω, (g ^ 2 * χ ^ 2) * W 2 (fun A => F A * F A) ω +
          (g ^ 2 * χ * m) * W 1 (fun A => F A * G A) ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
        let A := (hω 0).toFinset
        have hA : (A : Set (Fin 6 → ℤ)) = cluster ω 0 := (hω 0).coe_toFinset
        have hcard : 0 < (A.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (show A.Nonempty from
            ⟨0, (hω 0).mem_toFinset.mpr (mem_cluster_self ω 0)⟩)
        have hS (k : ℕ) (hk : 0 < (volumeMoment L β k).toReal) :
            (attachMoment L β A k).toReal =
              flowG L β * A.card * (volumeMoment L β k).toReal * attachRate L β k A := by
          rw [attachRate, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hg.ne' hcard.ne') hk.ne')]
        have hχ' : (volumeMoment L β 1).toReal = χ := by
          rw [volumeMoment_one]
          exact (chiReal_coe L β).symm
        have hs1 := hS 1 (hχ'.symm ▸ hχ)
        have hs2 := hS 2 hm0
        rw [hχ'] at hs1
        simp only [W, Auxiliary818.aReal, ← hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
          ENat.toENNReal_coe, ENNReal.toReal_natCast, pow_one, hs1, hs2, F, G]
        change _ / (A.card : ℝ) = _
        field_simp
        ring
      _ = _ := by
        have hi := integral_add (hF2.const_mul (g ^ 2 * χ ^ 2)) (hFG.const_mul (g ^ 2 * χ * m))
        rw [hi, integral_const_mul, integral_const_mul]
  rw [hraw, hvar, hcov]
  change (_ / (g ^ 2 * χ ^ 3 * zetaReal L β)) = _
  rw [show g ^ 2 * χ ^ 3 * zetaReal L β = g ^ 2 * χ ^ 2 * m by rw [hm]; ring]
  dsimp only [v]
  field_simp [hg.ne', hχ.ne', hm0.ne']
  ring
open Auxiliary839 (Site Config cube)
universe u

/-- eq:volume-forcing -/
theorem volume_forcing_identity_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_marked_attachment_means : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (h_spatial_mass_identities : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (spatialSecondMoment L β).toReal = chiReal L β * xiSqReal L β ∧
    chiReal L β * xiSqReal L β = chiReal L β ^ 2 * flowS L β)
    (h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
      (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    lossP2 L β < ⊤ ∧
    Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
        2 / 3 * vRate L β ^ 2 =
      6 * secondBiasedVar L β (attachRate L β 1) +
        6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
        (3 * (lossP2 L β).toReal +
            6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
              boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β) := by
  have _hSpatial := h_spatial_mass_identities
  intro m₂
  obtain ⟨c, hβc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hf (n : ℕ) (f : Finset (Finset (BoxVertex.{u} n)) → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      let J := Auxiliary2965.restrictedRate L (boxEquiv n)
      HasDerivAt (finiteExpectation J f) (finiteExpectation J (finiteGenerator J f) t) t := by
    let J := Auxiliary2965.restrictedRate L (boxEquiv.{u} n)
    have h := h_merger_generator_deriv (BoxVertex.{u} n) inferInstance inferInstance J
      (fun _ => NNReal.coe_nonneg _) f t ht
    simp only [← Auxiliary27.partition_eq_draft] at h
    exact h
  have hd := volume_second_derivative_transfer hL hc (ENNReal.coe_lt_coe.mp hβc) (h_box_truncation L).2.1
    (fun b hb => moment_finite_of_tail hb 2 ((h_subcritical_uniform_integrability L hL c hc).2.1 2)) hf
  have hnear : ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Ici 0) b := by
    have hs : ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ), (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hβ))
    filter_upwards [hs, self_mem_nhdsWithin (s := Ici (0 : ℝ))] with b hb hb₀
    simpa only [m₂, volumeMoment_two, Real.coe_toNNReal b hb₀] using
      (Auxiliary818.lattice_moment_deriv hL 2 (fun n _ ht => Auxiliary818.finite_moment_deriv
        h_merger_generator_deriv L 2 (Auxiliary818.boxSites n) (Auxiliary818.zero_boxSites n) ht) hb).differentiableWithinAt
  obtain ⟨_, _, _, _, hP₂, hQ, _⟩ := rank_one_path_deficit_loss_identities L β hβ 0
  obtain ⟨h₁, h₂, _⟩ := h_marked_attachment_means L hL β hβ
  have h₃ := (h_moment_generator L hL β hβ).2.1
  obtain ⟨hpath, hpathInt⟩ := pathRow_conditioned hL hβ (fun A E hE => h_cluster_conditioning_indep L β A 0 E hE)
  have hproducts : attachmentProducts L β = regionalMean L (pathRow L) univ 0 β + markedDeficit L β := by
    rw [hpath, attachmentProducts, markedDeficit, clusterAverageReal, clusterAverageReal,
      ← integral_add hpathInt hQ]
    apply integral_congr_ae
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    let A := (hω 0).toFinset
    have hA : (A : Set Site) = cluster ω 0 := (hω 0).coe_toFinset
    rw [← hA, finLift_coe, finLift_coe, finLift_coe, exteriorPath_mean hL hβ A,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    ring
  have hraw := hd.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg)
  refine ⟨hnear, hd.differentiableWithinAt, hP₂, hQ, ?_⟩
  have hden : flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β = flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β := by
    simp only [m₂, Real.toNNReal_coe, volumeSecondMoment_toReal_eq hβ]
    ring
  change _ = 6 * secondBiasedVar L β (attachRate L β 1) + 6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
    (3 * (lossP2 L β).toReal + 6 * markedDeficit L β) / (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)
  rw [hraw, hden, lossP2_row hβ hP₂]
  rw [show 6 * regionalMean L (pathRow L) univ 0 β - 3 * (lossP2 L β).toReal =
    6 * attachmentProducts L β - (3 * (lossP2 L β).toReal + 6 * markedDeficit L β) by rw [hproducts]; ring]
  rw [sub_div, mul_div_assoc, attachmentProducts_normalized hL hβ h₁ h₂ h₃]
  ring

end Z6
