module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustionAux2

/-! # Integral formulas for the deficit path kernel -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary843

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Auxiliary839 (Site Config cube moved edges)

private abbrev productLayers : Config × (Config × Config) ≃ᵐ Layers :=
  ((MeasurableEquiv.refl Config).prodCongr (MeasurableEquiv.piFinTwo (fun _ => Config)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Config) 0).symm

private theorem productLayers_preserving (L : ℕ) (b : ℝ≥0) :
    MeasurePreserving productLayers
      ((percolationMeasure L b).prod ((percolationMeasure L b).prod (percolationMeasure L b)))
      (upper L b) := by
  rw [show upper L b = Measure.pi (fun _ : Fin 3 => percolationMeasure L b) from Measure.infinitePi_eq_pi _]
  exact ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 => percolationMeasure L b) 0).symm _).comp
    ((MeasurePreserving.id _).prod ((measurePreserving_piFinTwo
      (fun _ : Fin 2 => percolationMeasure L b)).symm _))

@[simp] private theorem productLayers_one (a : Config) (p : Config × Config) :
    productLayers (a,p) 1 = p.1 := rfl

@[simp] private theorem productLayers_two (a : Config) (p : Config × Config) :
    productLayers (a,p) 2 = p.2 := rfl

@[expose] def outerRow {n : ℕ} [NeZero n] (L : ℕ) (D : Set Site) (x : Site)
    (f : Path n → E) (η : Config) : E :=
  if x ∈ D then (size (cluster (Auxiliary839.cut D η) x))⁻¹ •
    ∑' A : Path n, if valid D η x A then (pathWeight L A).toReal • f A else 0
  else 0

private theorem sample_fubini {n : ℕ} [NeZero n] [CompleteSpace E] (L : ℕ) (b : ℝ)
    (m : Mark n E) (D : Set Site) (x : Site) (f : Path n → E)
    (hs : Integrable (fun ω : Layers => sample L m D ω x) (upper L b.toNNReal))
    (hv : ∀ᵐ a ∂percolationMeasure L b.toNNReal, ∃ S : Finset (Path n), ∀ A ∉ S,
      ¬ valid D a x A ∨ pathWeight L A = 0)
    (hF : ∀ A, Integrable (fun p : Config × Config =>
        ∑' u, ∑' v, exterior L m D (productLayers ((fun _ => false),p)) A u v)
      ((percolationMeasure L b.toNNReal).prod (percolationMeasure L b.toNNReal)))
    (hf : ∀ A, (∫ p : Config × Config,
        (∑' u, ∑' v, exterior L m D (productLayers ((fun _ => false),p)) A u v)
        ∂((percolationMeasure L b.toNNReal).prod (percolationMeasure L b.toNNReal))) = f A) :
    rootMean L m D x b = ∫ a, outerRow L D x f a ∂percolationMeasure L b.toNNReal := by
  let μ := percolationMeasure L b.toNNReal
  let G (A : Path n) (p : Config × Config) :=
    ∑' u, ∑' v, exterior L m D (productLayers ((fun _ => false),p)) A u v
  change (∫ ω, sample L m D ω x ∂upper L b.toNNReal) = _
  have hp := productLayers_preserving L b.toNNReal
  rw [← hp.integral_comp']
  let T (p : Config × (Config × Config)) := sample L m D (productLayers p) x
  change (∫ p, T p ∂μ.prod (μ.prod μ)) = _
  have hT : Integrable T (μ.prod (μ.prod μ)) := hp.integrable_comp_of_integrable hs
  rw [integral_prod T hT]
  apply integral_congr_ae
  filter_upwards [hv] with a ha
  obtain ⟨S, hS⟩ := ha
  have hE (A : Path n) (p : Config × Config) (a' : Config) :
      (∑' u, ∑' v, exterior L m D (productLayers (a', p)) A u v) = G A p := by
    rcases p with ⟨u,v⟩
    rfl
  have hr (p : Config × Config) :
      sample L m D (productLayers (a,p)) x = outerRow L D x (fun A => G A p) a := by
    have h0 : productLayers (a,p) 0 = a := rfl
    simp only [sample, outerRow, h0]
    by_cases hx : x ∈ D
    · rw [ite_eq_left hx, ite_eq_left hx]
      apply congrArg ((size (cluster (Auxiliary839.cut D a) x))⁻¹ • ·)
      refine tsum_congr fun A => ?_
      by_cases hA : valid D a x A
      · simp only [pathTerm, h0, ite_eq_left hA, hE]
      · simp only [pathTerm, h0, ite_eq_right hA]
    · rw [ite_eq_right hx, ite_eq_right hx]
  change (∫ p, sample L m D (productLayers (a,p)) x ∂μ.prod μ) = _
  simp_rw [hr, outerRow]
  by_cases hx : x ∈ D
  · have hz (g : Path n → E) (A) (hA : A ∉ S) :
        (if valid D a x A then (pathWeight L A).toReal • g A else 0) = 0 := by
      rcases hS A hA with h | h <;> simp [h]
    simp_rw [ite_eq_left hx, tsum_eq_sum (s := S) (hz _)]
    rw [integral_smul, integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : valid D a x A
      · simp only [ite_eq_left hA, integral_smul]
        exact congrArg ((pathWeight L A).toReal • ·) (hf A)
      · simp only [ite_eq_right hA, integral_zero]
    · intro A _
      by_cases hA : valid D a x A
      · simp only [ite_eq_left hA]
        change Integrable ((pathWeight L A).toReal • G A) (μ.prod μ)
        exact Integrable.smul (pathWeight L A).toReal (hF A)
      · simp only [ite_eq_right hA]
        exact (integrable_const (μ := μ.prod μ) (0 : E))
  · simp only [ite_eq_right hx, integral_zero]

abbrev Kcut (D : Set Site) (ω : Config) (u : Site) :=
  {x | u ∈ D ∧ x ∈ cluster (Auxiliary839.cut D ω) u}

private theorem cut_compl (U : Finset Site) (ω : Config) :
    Auxiliary839.cut ((U : Set Site)ᶜ) ω = closeAt U ω := by
  funext e
  have h : (∀ x ∈ e.1, x ∈ (U : Set Site)ᶜ) ↔ ¬∃ x ∈ U, x ∈ e.1 := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, not_exists, not_and]
    exact ⟨fun h x hx ha => h x ha hx, fun h x hx ha => h x ha hx⟩
  by_cases he : ∃ x ∈ U, x ∈ e.1
  · simp only [Auxiliary839.cut, closeAt, ite_eq_right (mt h.mp (not_not_intro he)), ite_eq_left he]
  · simp only [Auxiliary839.cut, closeAt, ite_eq_left (h.mpr he), ite_eq_right he]

theorem Kcut_compl (U : Finset Site) (ω : Config) (x : Site) :
    Kcut ((U : Set Site)ᶜ) ω x = clusterOff U ω x := by
  simp only [Kcut, Set.mem_compl_iff, Finset.mem_coe, cut_compl, clusterOff]

private theorem cut_volume_finite {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (x : Site) (p : ℕ) :
    ∫⁻ ω, ((cluster (Auxiliary839.cut D ω) x).encard : ℝ≥0∞)^p ∂percolationMeasure L b < ⊤ := by
  let g (ω : Config) := ((cluster ω x).encard : ℝ≥0∞)^p
  have hg : Measurable g := (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const _
  refine (lintegral_mono fun ω => pow_le_pow_left' (ENat.toENNReal_le.mpr
    (Set.encard_le_encard (cluster_mono (Auxiliary839.cut_le D ω) x))) _).trans_lt ?_
  rw [← (measurePreserving_shiftConfig L b x).lintegral_comp hg]
  have H (ω : Config) : g (shiftConfig x ω) = ((cluster ω 0).encard : ℝ≥0∞)^p := by
    dsimp only [g]
    simpa only [zero_add] using congrArg (fun Z : Set Site => (Z.encard : ℝ≥0∞)^p) (cluster_shiftConfig x ω 0) |>.trans
      (by rw [(add_left_injective x).encard_image])
  simp_rw [H]
  exact volumeMoment_lt_top hb p

private theorem cut_volume_integrable {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (x : Site) (p : ℕ) :
    Integrable (fun ω => size (cluster (Auxiliary839.cut D ω) x)^p) (percolationMeasure L b) := by
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun ω => size (cluster (Auxiliary839.cut D ω) x)^p) _ from
      (((Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster x).comp
        (measurable_cut D))).ennreal_toReal).pow_const _).aestronglyMeasurable)
    (ae_of_all _ fun _ => pow_nonneg ENNReal.toReal_nonneg _)]
  refine ((lintegral_mono (fun ω => ?_)).trans_lt (cut_volume_finite hb D x p)).ne
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact pow_le_pow_left' ENNReal.ofReal_toReal_le _

private theorem moment_real {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) {x : Site} (hx : x ∈ D) (p : ℕ) :
    (∫ ω, size (cluster (Auxiliary839.cut D ω) x)^p ∂percolationMeasure L b) =
    (∫⁻ ω, ((Kcut D ω x).encard : ℝ≥0∞)^p ∂percolationMeasure L b).toReal := by
  simp only [Kcut, hx, true_and, Set.ofPred_mem_eq]
  let f (ω : Config) := ((cluster (Auxiliary839.cut D ω) x).encard : ℝ≥0∞)^p
  have hf : Measurable f := (Bridge.measurable_coe_encard.comp
    ((Bridge.measurable_cluster x).comp (measurable_cut D))).pow_const _
  change (∫ ω, size (cluster (Auxiliary839.cut D ω) x)^p ∂percolationMeasure L b) =
    (∫⁻ ω, f ω ∂percolationMeasure L b).toReal
  rw [← integral_toReal hf.aemeasurable (ae_lt_top hf (cut_volume_finite hb D x p).ne)]
  simp only [f, ENNReal.toReal_pow]

private theorem mixed_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (p : ℕ) (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hU : Integrable (fun x => u x^(p+1)) μ) (hV : Integrable (fun x => v x^(p+1)) μ) :
    Integrable (fun x => u x * v x^p) μ := by
  apply (hU.add hV).mono' (hu.mul (hv.pow_const _)).aestronglyMeasurable
  filter_upwards with x
  change ‖u x * v x^p‖ ≤ u x^(p+1) + v x^(p+1)
  rw [Real.norm_of_nonneg (mul_nonneg (hu0 x) (pow_nonneg (hv0 x) _))]
  rcases le_total (u x) (v x) with h | h
  · calc
      _ ≤ v x * v x^p := mul_le_mul_of_nonneg_right h (pow_nonneg (hv0 x) _)
      _ ≤ _ := by rw [← pow_succ']; exact le_add_of_nonneg_left (pow_nonneg (hu0 x) _)
  · calc
      _ ≤ u x * u x^p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv0 x) h _) (hu0 x)
      _ ≤ _ := by rw [← pow_succ']; exact le_add_of_nonneg_right (pow_nonneg (hv0 x) _)

private theorem phase_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (k : EuclideanSpace ℝ (Fin 6)) {U V : Ω → Set Site} (hu : Measurable U) (hv : Measurable V)
    (hfin : ∀ᵐ ω ∂μ, (U ω).Finite ∧ (V ω).Finite)
    (hvol : Integrable (fun ω => size (U ω) * size (V ω)) μ) :
    let P (p : Site × Site) := F16.latticePhase k (p.2-p.1) *
      ((μ {ω | p.1 ∈ U ω ∧ p.2 ∈ V ω}).toReal : ℂ)
    Integrable (fun ω => phaseMark (n := 1) k (fun _ => ∅) (U ω) (V ω)) μ ∧
    Summable P ∧ (∫ ω, phaseMark (n := 1) k (fun _ => ∅) (U ω) (V ω) ∂μ) = ∑' p, P p := by
  let F (p : Site × Site) (ω : Ω) := if p.1 ∈ U ω ∧ p.2 ∈ V ω then
    F16.latticePhase k (p.2-p.1) else 0
  have hme (p : Site × Site) : MeasurableSet {ω | p.1 ∈ U ω ∧ p.2 ∈ V ω} :=
    measurableSet_setOfPred.mpr (hu.mem.and hv.mem)
  have hF (p) : Integrable (F p) μ := by
    let ev := {ω | p.1 ∈ U ω ∧ p.2 ∈ V ω}
    have hp : Integrable (ev.indicator (fun _ : Ω => F16.latticePhase k (p.2-p.1))) μ :=
      (integrable_const _).indicator (hme p)
    apply hp.congr (ae_of_all _ fun ω => ?_)
    rw [Set.indicator_apply]
    by_cases h : p.1 ∈ U ω ∧ p.2 ∈ V ω <;> simp [ev, F, h]
  have hs (ω) (h : (U ω).Finite ∧ (V ω).Finite) :
      ∑' p : Site × Site, ‖F p ω‖ₑ = ENNReal.ofReal (size (U ω) * size (V ω)) := by
    let S := h.1.toFinset ×ˢ h.2.toFinset
    have hmem (p : Site × Site) : p ∈ S ↔ p.1 ∈ U ω ∧ p.2 ∈ V ω := by simp [S]
    rw [tsum_eq_sum (s := S) (fun p hp => by simp only [F, ite_eq_right (show ¬(p.1 ∈ U ω ∧ p.2 ∈ V ω) from fun h => hp ((hmem _).mpr h)), eNorm_zero])]
    calc
      _ = ∑ _p ∈ S, (1 : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp [F, (hmem _).mp hp, F16.latticePhase, eNorm_eq_nnNorm]
      _ = _ := by
        simp [S, size, h.1.encard_eq_coe_toFinset_card, h.2.encard_eq_coe_toFinset_card,
          Finset.card_product, ENNReal.ofReal_mul]
  have ht : ∑' p, ∫⁻ ω, ‖F p ω‖ₑ ∂μ ≠ ∞ := by
    rw [← lintegral_tsum fun p => (hF p).eNorm.aemeasurable]
    rw [lintegral_congr_ae (hfin.mono hs)]
    exact (lintegral_ofReal_ne_top_iff_integrable hvol.aestronglyMeasurable
      (ae_of_all _ fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mpr hvol
  have hsum : Summable (fun p => ∫ ω, ‖F p ω‖ ∂μ) := by
    have h := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top ht)
    convert h using 1
    funext p
    simp only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal]
    exact integral_norm_eq_lintegral_eNorm (hF p).aestronglyMeasurable
  have hc : ∀ᵐ ω ∂μ, phaseMark (n := 1) k (fun _ => ∅) (U ω) (V ω) = ∑' p, F p ω := by
    filter_upwards [hfin] with ω h
    have hs' : Summable fun p => F p ω := summable_of_ne_finset_zero
      (s := h.1.toFinset ×ˢ h.2.toFinset) fun p hp => by
        have hnp : ¬ (p.1 ∈ U ω ∧ p.2 ∈ V ω) := by simpa only [Finset.mem_product, Set.Finite.mem_toFinset] using hp
        exact ite_eq_right hnp
    exact hs'.tsum_prod.symm
  have hi : Integrable (fun ω => ∑' p, F p ω) μ := by
    have hmf (p : Site × Site) : Measurable (F p) := measurable_const.ite (hme p) measurable_const
    refine hvol.mono' (Measurable.tsum hmf).aestronglyMeasurable ?_
    filter_upwards [hfin] with ω hw
    have hf' : Summable fun p => ‖F p ω‖ := summable_of_ne_finset_zero
      (s := hw.1.toFinset ×ˢ hw.2.toFinset) fun p hp => by
        have hnp : ¬ (p.1 ∈ U ω ∧ p.2 ∈ V ω) := by simpa only [Finset.mem_product, Set.Finite.mem_toFinset] using hp
        simp only [F, ite_eq_right hnp, norm_zero]
    refine (norm_tsum_le_tsum_norm hf').trans_eq ?_
    rw [← ENNReal.toReal_ofReal (show 0 ≤ size (U ω) * size (V ω) by positivity), ← hs ω hw]
    have he : ∀ p : Site × Site, ‖F p ω‖ₑ ≠ ⊤ := fun p => by rw [eNorm_eq_nnNorm]; exact ENNReal.coe_ne_top
    simpa only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] using (ENNReal.tsum_toReal_eq he).symm
  have hcoord (p : Site × Site) : (∫ ω, F p ω ∂μ) = F16.latticePhase k (p.2-p.1) *
      ((μ {ω | p.1 ∈ U ω ∧ p.2 ∈ V ω}).toReal : ℂ) := by
    have h : F p = {ω | p.1 ∈ U ω ∧ p.2 ∈ V ω}.indicator (fun _ => F16.latticePhase k (p.2-p.1)) := by
      funext ω
      rw [Set.indicator_apply]
      by_cases h : p.1 ∈ U ω ∧ p.2 ∈ V ω <;> simp [F, h]
    simp [h, integral_indicator (hme p), integral_const, Complex.real_smul, mul_comm, Measure.real]
  refine ⟨hi.congr (hc.mono fun _ h => h.symm), ?_, ?_⟩
  · simpa only [hcoord] using hsum.of_norm_bounded (fun p => norm_integral_le_integral_norm (F p))
  · rw [integral_congr_ae hc, integral_tsum (fun p => (hF p).aestronglyMeasurable) ht]
    exact tsum_congr hcoord

private theorem cut_pair_data {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (u v : Site) (p : ℕ) (j : Fin 2) :
    let μ := percolationMeasure L b
    let U (ω : Config × Config) := cluster (Auxiliary839.cut D ω.1) u
    let V (ω : Config × Config) := cluster (Auxiliary839.cut D (if j = 0 then ω.1 else ω.2)) v
    Measurable U ∧ Measurable V ∧
      (∀ᵐ ω ∂μ.prod μ, (U ω).Finite ∧ (V ω).Finite) ∧
      Integrable (fun ω => size (U ω) * size (V ω)^p) (μ.prod μ) := by
  let μ := percolationMeasure L b
  have me (x : Site) := (Bridge.measurable_cluster x).comp (measurable_cut D)
  have fi (x : Site) : ∀ᵐ ω ∂μ, (cluster (Auxiliary839.cut D ω) x).Finite := by
    have hme : Measurable (fun ω : Config => ((cluster (Auxiliary839.cut D ω) x).encard : ℝ≥0∞)) :=
      Bridge.measurable_coe_encard.comp (me x)
    have hh := ae_lt_top hme (by simpa only [pow_one] using (cut_volume_finite hb D x 1).ne)
    exact hh.mono fun ω h => Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp h.ne)
  have hju : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hjv : MeasurePreserving (fun ω : Config × Config => if j = 0 then ω.1 else ω.2) (μ.prod μ) μ := by
    by_cases hj : j = 0
    · simpa only [ite_eq_left hj] using hju
    · simpa only [ite_eq_right hj] using (measurePreserving_snd : MeasurePreserving Prod.snd (μ.prod μ) μ)
  have hmu := (me u).comp hju.measurable
  have hmv := (me v).comp hjv.measurable
  refine ⟨hmu, hmv, (hju.quasiMeasurePreserving.ae (fi u)).and (hjv.quasiMeasurePreserving.ae (fi v)), ?_⟩
  exact mixed_integrable p
    (Bridge.measurable_coe_encard.comp hmu).ennreal_toReal
    (Bridge.measurable_coe_encard.comp hmv).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (hju.integrable_comp_of_integrable (cut_volume_integrable hb D u (p+1)))
    (hjv.integrable_comp_of_integrable (cut_volume_integrable hb D v (p+1)))

abbrev exteriorPair (D : Set Site) (p : Config × Config) (u v : Site) :=
  (cluster (Auxiliary839.cut D p.1) u, cluster (Auxiliary839.cut D p.2) v, cluster (Auxiliary839.cut D p.1) v)

private def distinctV (D : Set Site) (p : Config × Config) (u v : Site) : Set Site :=
  if v ∈ (exteriorPair D p u v).1 then ∅ else (exteriorPair D p u v).2.2

private theorem distinctV_data {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (u v : Site) (p : ℕ) :
    let μ := percolationMeasure L b
    let U (ω : Config × Config) := (exteriorPair D ω u v).1
    let V (ω : Config × Config) := distinctV D ω u v
    Measurable U ∧ Measurable V ∧
      (∀ᵐ ω ∂μ.prod μ, (U ω).Finite ∧ (V ω).Finite) ∧
      Integrable (fun ω => size (U ω) * size (V ω)^p) (μ.prod μ) := by
  obtain ⟨hu,hv,hfin,hi⟩ := cut_pair_data hb D u v p 0
  let U (ω : Config × Config) := (exteriorPair D ω u v).1
  let V (ω : Config × Config) := (exteriorPair D ω u v).2.2
  let W (ω : Config × Config) := distinctV D ω u v
  change Measurable U ∧ Measurable W ∧ _ ∧ _
  have he : MeasurableSet {x : Config × Config | v ∈ U x} :=
    measurableSet_setOfPred.mpr hu.mem
  have hh : Measurable W := measurable_const.ite he (by simpa only [ite_true] using hv)
  have hW (ω) : W ω = if v ∈ U ω then ∅ else V ω := rfl
  refine ⟨hu, hh, hfin.mono ?_, ?_⟩
  · intro ω hω
    exact ⟨hω.1, by change (W ω).Finite; rw [hW]; split <;> simp_all [V]⟩
  · have hI : Integrable (fun ω => size (U ω) * size (V ω)^p)
        ((percolationMeasure L b).prod (percolationMeasure L b)) := by
      simpa only [ite_true] using hi
    refine hI.mono' (((Bridge.measurable_coe_encard.comp hu).ennreal_toReal.mul
      ((Bridge.measurable_coe_encard.comp hh).ennreal_toReal.pow_const p)).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    change ‖size (U ω) * size (W ω)^p‖ ≤ size (U ω) * size (V ω)^p
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg ENNReal.toReal_nonneg _)), hW]
    split
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply pow_le_pow_left₀ ENNReal.toReal_nonneg
      simp
    · rfl

private theorem distinct_iff (D : Set Site) (ω : Config) {u v : Site} (hu : u ∈ D) (hv : v ∈ D) :
    Kcut D ω u ≠ Kcut D ω v ↔ v ∉ cluster (Auxiliary839.cut D ω) u := by
  simp only [Kcut, hu, hv, true_and, Set.ofPred_mem_eq]
  exact not_congr ⟨fun h => h ▸ mem_cluster_self _ _, fun h => (cluster_eq_of_mem h).symm⟩

private theorem integral_same_volume {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) {u v : Site} (hu : u ∈ D) (hv : v ∈ D) (p : ℕ) (hp : p ≠ 0) :
    (∫ q : Config × Config, size (exteriorPair D q u v).1 * size (distinctV D q u v)^p
      ∂((percolationMeasure L b).prod (percolationMeasure L b))) =
      (∫⁻ ω in {ω | Kcut D ω u ≠ Kcut D ω v},
        ((Kcut D ω u).encard : ℝ≥0∞) * ((Kcut D ω v).encard : ℝ≥0∞)^p
        ∂percolationMeasure L b).toReal := by
  let μ := percolationMeasure L b
  let f (ω : Config) := ((Kcut D ω u).encard : ℝ≥0∞) * ((Kcut D ω v).encard : ℝ≥0∞)^p
  let A := {ω | Kcut D ω u ≠ Kcut D ω v}
  have hA : MeasurableSet A := by
    apply measurableSet_setOfPred.mpr
    simp only [distinct_iff D _ hu hv]
    exact (((Bridge.measurable_cluster u).comp (measurable_cut D)).mem (a := v)).not
  have hm (x : Site) (hx : x ∈ D) :
      Measurable (fun ω : Config => ((Kcut D ω x).encard : ℝ≥0∞)) := by
    simp only [Kcut, hx, true_and, Set.ofPred_mem_eq]
    exact Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster x).comp (measurable_cut D))
  have hf : Measurable f := (hm u hu).mul ((hm v hv).pow_const p)
  have ht (x : Site) (hx : x ∈ D) : ∀ᵐ ω ∂μ, (Kcut D ω x).encard ≠ ⊤ := by
    have hme : Measurable (fun ω : Config => ((cluster (Auxiliary839.cut D ω) x).encard : ℝ≥0∞)) :=
      Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster x).comp (measurable_cut D))
    have h := ae_lt_top hme (by simpa only [pow_one] using (cut_volume_finite hb D x 1).ne)
    exact h.mono fun ω hω => by simpa [Kcut, hx] using (ENat.toENNReal_ne_top.mp hω.ne)
  have hft : ∀ᵐ ω ∂μ.restrict A, f ω < ⊤ := ae_restrict_of_ae <| (ht u hu).and (ht v hv)
    |>.mono fun ω hω => (ENNReal.mul_ne_top (ENat.toENNReal_ne_top.mpr hω.1)
      (ENNReal.pow_ne_top (ENat.toENNReal_ne_top.mpr hω.2))).lt_top
  rw [← integral_toReal hf.aemeasurable hft, ← integral_indicator hA,
    ← one_smul ℝ (∫ (ω : Config), A.indicator (fun x => (f x).toReal) ω ∂μ)]
  have hμ : μ.real univ = 1 := by simp [Measure.real]
  rw [← hμ, ← integral_fun_fst (μ := μ) (ν := μ)]
  apply integral_congr_ae (ae_of_all _ fun q => ?_)
  have hmem : q.1 ∈ A ↔ v ∉ cluster (Auxiliary839.cut D q.1) u := distinct_iff D _ hu hv
  rw [Set.indicator_apply]
  by_cases h : v ∈ cluster (Auxiliary839.cut D q.1) u
  · rw [ite_eq_right (mt hmem.mp (not_not_intro h))]
    simp [distinctV, h, size, hp]
  · rw [ite_eq_left (hmem.mpr h)]
    simp [distinctV, h, f, Kcut, hu, hv, size, ENNReal.toReal_mul, ENNReal.toReal_pow]

abbrev volumeAt (L : ℕ) (b : ℝ≥0) (p : ℕ) (D : Set Site) (u : Site) :=
  (∫⁻ ω, ((Kcut D ω u).encard : ℝ≥0∞)^p ∂percolationMeasure L b).toReal

@[expose] def volDef (L : ℕ) (b : ℝ≥0) (p : ℕ) (D : Set Site) (u v : Site) : ℝ :=
  volumeAt L b 1 D u * volumeAt L b p D v -
    (∫⁻ ω in {ω | Kcut D ω u ≠ Kcut D ω v},
      ((Kcut D ω u).encard : ℝ≥0∞) * ((Kcut D ω v).encard : ℝ≥0∞)^p
      ∂percolationMeasure L b).toReal

@[expose] def vertexDef (L : ℕ) (b : ℝ≥0) (D : Set Site) (u z v y : Site) : ℝ :=
  let μ := percolationMeasure L b
  (μ {ω | z ∈ Kcut D ω u} * μ {ω | y ∈ Kcut D ω v}).toReal -
      (μ {ω | z ∈ Kcut D ω u ∧ y ∈ Kcut D ω v ∧ v ∉ Kcut D ω u}).toReal

abbrev phasedDef (L : ℕ) (b : ℝ≥0) (D : Set Site) (k : EuclideanSpace ℝ (Fin 6)) (u v : Site) :=
  ∑' z, ∑' y, F16.latticePhase k (y-z) * (vertexDef L b D u z v y : ℂ)

theorem volume_pair_data {n : ℕ} [NeZero n] {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin n) (p j : ℕ) (hp : p ≠ 0)
    (A : Path n) (D : Set Site) {u v : Site} (hu : u ∈ D) (hv : v ∈ D) :
    let μ := percolationMeasure L b
    let f (q : Config × Config) := volMark i p j A (exteriorPair D q u v).1 (exteriorPair D q u v).2.1 -
      (if v ∈ (exteriorPair D q u v).1 then 0 else
        volMark i p j A (exteriorPair D q u v).1 (exteriorPair D q u v).2.2)
    Integrable f (μ.prod μ) ∧ (∫ q, f q ∂μ.prod μ) = (A i).card ^ j * volDef L b p D u v := by
  let μ := percolationMeasure L b
  have hrewrite (q : Config × Config) :
      (if v ∈ (exteriorPair D q u v).1 then 0 else
        volMark i p j A (exteriorPair D q u v).1 (exteriorPair D q u v).2.2) =
      volMark i p j A (exteriorPair D q u v).1 (distinctV D q u v) := by
    unfold distinctV
    split <;> simp_all [volMark, size]
  have hSep := (cut_pair_data hb D u v p 1).2.2.2
  have hDist := (distinctV_data hb D u v p).2.2.2
  simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hSep
  change Integrable (fun q => _ - (if v ∈ (exteriorPair D q u v).1 then 0 else
    volMark i p j A (exteriorPair D q u v).1 (exteriorPair D q u v).2.2)) (μ.prod μ) ∧
    (∫ q, _ - (if v ∈ (exteriorPair D q u v).1 then 0 else
      volMark i p j A (exteriorPair D q u v).1 (exteriorPair D q u v).2.2) ∂μ.prod μ) = _
  simp_rw [hrewrite]
  simp only [volMark, mul_assoc]
  refine ⟨(hSep.const_mul _).sub (hDist.const_mul _), ?_⟩
  let hE1 (q : Config × Config) := ((A i).card : ℝ) ^ j * (size (cluster (Auxiliary839.cut D q.1) u) *
    size (cluster (Auxiliary839.cut D q.2) v)^p)
  let hE2 (q : Config × Config) := ((A i).card : ℝ) ^ j * (size (cluster (Auxiliary839.cut D q.1) u) *
    size (distinctV D q u v)^p)
  have hI1 : Integrable hE1 (μ.prod μ) := hSep.const_mul _
  have hI2 : Integrable hE2 (μ.prod μ) := hDist.const_mul _
  change (∫ q, hE1 q - hE2 q ∂μ.prod μ) = _
  rw [integral_sub hI1 hI2]
  unfold hE1 hE2
  rw [integral_const_mul, integral_const_mul]
  rw [show (∫ q : Config × Config, size (cluster (Auxiliary839.cut D q.1) u) *
      size (distinctV D q u v)^p ∂μ.prod μ) = _ from integral_same_volume hb D hu hv p hp,
    volDef, mul_sub]
  refine congrArg (fun t : ℝ => (A i).card ^ j * t - _) ?_
  rw [integral_prod_mul (μ := μ) (ν := μ) (fun ω => size (cluster (Auxiliary839.cut D ω) u))
    (fun ω => size (cluster (Auxiliary839.cut D ω) v)^p)]
  have hOne := moment_real hb D hu 1
  simp only [pow_one] at hOne
  rw [hOne, moment_real hb D hv p]
  simp only [volumeAt, pow_one]

private theorem exterior_integrate {n : ℕ} [NeZero n] [CompleteSpace E]
    (L : ℕ) (m : Mark n E) (D : Set Site) (A : Path n) (μ : Measure Config)
    (g : Site → Site → E)
    (hg : ∀ u v, let T := D \ (pathUnion A : Set Site)
      u ∈ T → v ∈ T →
      let f (q : Config × Config) := m A (exteriorPair T q u v).1 (exteriorPair T q u v).2.1 -
        (if v ∈ (exteriorPair T q u v).1 then 0 else
          m A (exteriorPair T q u v).1 (exteriorPair T q u v).2.2)
      Integrable f (μ.prod μ) ∧ (∫ q, f q ∂μ.prod μ) = g u v) :
    let f (q : Config × Config) := ∑' u, ∑' v, exterior L m D (productLayers ((fun _ => false), q)) A u v
    Integrable f (μ.prod μ) ∧ (∫ q, f q ∂μ.prod μ) = ∑' u, ∑' v,
      if u ∈ D \ (pathUnion A : Set Site) ∧ v ∈ D \ (pathUnion A : Set Site) then
        (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v) • g u v else 0 := by
  let X := (Auxiliary839.near_finite L (A 0).finite_toSet).toFinset
  let Y := (Auxiliary839.near_finite L (A (Fin.rev 0)).finite_toSet).toFinset
  let F (u v) (q : Config × Config) := exterior L m D (productLayers ((fun _ => false),q)) A u v
  let G (u v) := if u ∈ D \ (pathUnion A : Set Site) ∧ v ∈ D \ (pathUnion A : Set Site)
      then (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v) • g u v else 0
  have hF (u v) : Integrable (F u v) (μ.prod μ) ∧ (∫ q, F u v q ∂μ.prod μ) = G u v := by
    by_cases h : u ∈ D \ (pathUnion A : Set Site) ∧ v ∈ D \ (pathUnion A : Set Site)
    · obtain ⟨hi, he⟩ := hg u v h.1 h.2
      refine ⟨?_, ?_⟩
      · simp only [F, exterior, ite_eq_left h, productLayers_one, productLayers_two]
        exact Integrable.smul (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v) hi
      · simp only [F, exterior, ite_eq_left h, G, productLayers_one, productLayers_two, integral_smul, ← he]
        rfl
    · simp only [F, G, exterior, ite_eq_right h, integral_zero]
      exact ⟨integrable_zero _ _ _, True.intro⟩
  have hzero (u v) (h : u ∉ X ∨ v ∉ Y) : attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v = 0 := by
    rcases h with hu | hv
    · exact mul_eq_zero.mpr (.inl (by by_contra h; exact hu (by simpa [X] using attach_mem_near h)))
    · exact mul_eq_zero.mpr (.inr (by by_contra h; exact hv (by simpa [Y] using attach_mem_near h)))
  have hzF (q u v) (h : u ∉ X ∨ v ∉ Y) : F u v q = 0 := by simp [F, exterior, hzero _ _ h]
  have hzG (u v) (h : u ∉ X ∨ v ∉ Y) : G u v = 0 := by simp [G, hzero _ _ h]
  have trim (K : Site → Site → E) (hK : ∀ u v, u ∉ X ∨ v ∉ Y → K u v = 0) :
      ∑' u, ∑' v, K u v = ∑ u ∈ X, ∑ v ∈ Y, K u v := by
    rw [tsum_eq_sum fun u hu => by simp only [hK u _ (.inl hu), tsum_zero]]
    exact Finset.sum_congr rfl fun u _ => tsum_eq_sum fun v hv => hK u v (.inr hv)
  change Integrable (fun q => ∑' u, ∑' v, F u v q) _ ∧
    (∫ q, ∑' u, ∑' v, F u v q ∂μ.prod μ) = ∑' u, ∑' v, G u v
  simp_rw [trim _ (hzF _), trim G hzG]
  have hi (u) : Integrable (fun q => ∑ v ∈ Y, F u v q) (μ.prod μ) :=
    integrable_finsetSum _ fun v _ => (hF u v).1
  refine ⟨integrable_finsetSum _ fun u _ => hi u, ?_⟩
  rw [integral_finsetSum _ (fun u _ => hi u)]
  exact Finset.sum_congr rfl fun u _ => by
    rw [integral_finsetSum _ (fun v _ => (hF u v).1)]
    exact Finset.sum_congr rfl fun v _ => (hF u v).2

theorem phase_pair_data {n : ℕ} {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : EuclideanSpace ℝ (Fin 6))
    (A : Path n) (D : Set Site) {u v : Site} (hu : u ∈ D) (hv : v ∈ D) :
    let μ := percolationMeasure L b
    let f (q : Config × Config) :=
      phaseMark k A (exteriorPair D q u v).1 (exteriorPair D q u v).2.1 -
      (if v ∈ (exteriorPair D q u v).1 then 0 else
        phaseMark k A (exteriorPair D q u v).1 (exteriorPair D q u v).2.2)
    Integrable f (μ.prod μ) ∧ (∫ q, f q ∂μ.prod μ) = phasedDef L b D k u v := by
  let μ := percolationMeasure L b
  have hV (q : Config × Config) :
      (if v ∈ (exteriorPair D q u v).1 then 0 else
        phaseMark k A (exteriorPair D q u v).1 (exteriorPair D q u v).2.2) =
      phaseMark k (fun _ : Fin 1 => ∅) (exteriorPair D q u v).1 (distinctV D q u v) := by
    unfold distinctV
    split <;> simp [phaseMark]
  obtain ⟨hU,hV',hf,hi⟩ := cut_pair_data hb D u v 1 1
  obtain ⟨hU',hW,hf',hi'⟩ := distinctV_data hb D u v 1
  obtain ⟨h1,s1,e1⟩ := phase_integral k hU hV' hf (by simpa only [pow_one, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using hi)
  simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h1 s1 e1
  obtain ⟨h2,s2,e2⟩ := phase_integral k hU' hW hf' (by simpa only [pow_one] using hi')
  simp only [hV]
  have hA (q : Config × Config) :
      phaseMark k A (exteriorPair D q u v).1 (exteriorPair D q u v).2.1 =
      phaseMark k (fun _ : Fin 1 => ∅) (exteriorPair D q u v).1 (exteriorPair D q u v).2.1 := rfl
  simp_rw [hA]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, e1, e2, ← s1.tsum_sub s2, (s1.sub s2).tsum_prod]
  refine tsum_congr fun z => tsum_congr fun y => ?_
  have hprod :
      (μ.prod μ) {q : Config × Config |
        z ∈ cluster (Auxiliary839.cut D q.1) u ∧ y ∈ cluster (Auxiliary839.cut D q.2) v} =
      (μ {ω | z ∈ Kcut D ω u} * μ {ω | y ∈ Kcut D ω v}) := by
    change μ.prod μ ({ω | z ∈ cluster (Auxiliary839.cut D ω) u} ×ˢ
      {ω | y ∈ cluster (Auxiliary839.cut D ω) v}) = _
    simp [Kcut, hu, hv, Measure.prod_prod]
  have hfme (u : Site) : Measurable (fun ω : Config => cluster (Auxiliary839.cut D ω) u) :=
    (Bridge.measurable_cluster u).comp (measurable_cut D)
  have hset : MeasurableSet {ω : Config |
      z ∈ cluster (Auxiliary839.cut D ω) u ∧ y ∈ cluster (Auxiliary839.cut D ω) v ∧
        v ∉ cluster (Auxiliary839.cut D ω) u} :=
    measurableSet_setOfPred.mpr ((hfme u).mem.and ((hfme v).mem.and ((hfme u).mem.not)))
  have hdist : (μ.prod μ) {q : Config × Config |
      z ∈ (exteriorPair D q u v).1 ∧ y ∈ distinctV D q u v} =
      μ {ω | z ∈ Kcut D ω u ∧ y ∈ Kcut D ω v ∧ v ∉ Kcut D ω u} := by
    have hm : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
    simp only [Kcut, hu, hv, true_and, Set.ofPred_mem_eq]
    rw [← hm.measure_preimage hset.nullMeasurableSet]
    congr 1 with q
    simp only [distinctV, Set.mem_preimage, Set.mem_ofPred_eq]
    by_cases h : v ∈ cluster (Auxiliary839.cut D q.1) u <;> simp [h]
  change F16.latticePhase k (y-z) * (((μ.prod μ) {q | z ∈ cluster (Auxiliary839.cut D q.1) u ∧
      y ∈ cluster (Auxiliary839.cut D q.2) v}).toReal : ℂ) -
    F16.latticePhase k (y-z) * (((μ.prod μ) {q | z ∈ (exteriorPair D q u v).1 ∧
      y ∈ distinctV D q u v}).toReal : ℂ) = _
  rw [hprod, hdist, vertexDef, Complex.ofReal_sub, mul_sub]

abbrev TailBound (L : ℕ) (b : ℝ≥0) (a C : ℝ) :=
  ∀ r : ℕ, percolationMeasure L b {ω | ∃ y ∈ cluster ω 0, (r : ℝ) ≤ ‖y‖} ≤
    ENNReal.ofReal (C * Real.exp (-(a * r)))

@[expose] def endpoint {n : ℕ} [NeZero n] (L : ℕ) (D : Set Site) (A : Path n)
    (g : Site → Site → E) : E :=
  ∑' u, ∑' v, if u ∈ D \ (pathUnion A : Set Site) ∧ v ∈ D \ (pathUnion A : Set Site)
    then (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v) • g u v else 0

theorem root_formula {n : ℕ} [NeZero n] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {L : ℕ} (hL : 1 ≤ L) (b : ℝ) {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (ht : TailBound L b.toNNReal a C)
    (m : Mark n E) (hm : ∀ A, Measurable (fun p : Set Site × Set Site => m A p.1 p.2))
    (hm' : ∀ z A U V, m (pathShift z n A) (moved z U) (moved z V) = m A U V)
    (d : ℕ) (hmark : ∀ Q : Finset Site, ∀ A : Path n, (∀ j, A j ⊆ Q) →
      ∀ U V : Set Site, U ⊆ Q → V ⊆ Q → ‖m A U V‖ ≤ (Q.card : ℝ)^d)
    (D : Set Site) (x : Site) (g : Path n → Site → Site → E)
    (hg : ∀ A u v, let T := D \ (pathUnion A : Set Site)
      u ∈ T → v ∈ T →
      let f (q : Config × Config) := m A (exteriorPair T q u v).1 (exteriorPair T q u v).2.1 -
        (if v ∈ (exteriorPair T q u v).1 then 0 else
          m A (exteriorPair T q u v).1 (exteriorPair T q u v).2.2)
      Integrable f ((percolationMeasure L b.toNNReal).prod (percolationMeasure L b.toNNReal)) ∧
      (∫ q, f q ∂(percolationMeasure L b.toNNReal).prod (percolationMeasure L b.toNNReal)) = g A u v) :
    rootMean L m D x b =
      ∫ a, outerRow L D x (fun A => endpoint L D A (g A)) a ∂percolationMeasure L b.toNNReal := by
  let μ := percolationMeasure L b.toNNReal
  let z := -x
  let D' := moved z D
  have hp := shiftLayers_law L b.toNNReal z
  obtain ⟨hgood, hpow⟩ := radius_integrable L n b.toNNReal ha hC ht
  have hInt : Integrable (fun ω : Layers => sample L m D' ω 0) (upper L b.toNNReal) := by
    apply ((hpow (2*n+4+d)).const_mul 2).mono' (sample_measurable L m hm _ _).aestronglyMeasurable
    filter_upwards [hgood] with ω hω
    refine (sample_bound hω hL m _ (by positivity) (hmark _) D' ω (fun _ => le_rfl)).trans_eq ?_
    rw [pow_add]
    ring
  have hs : Integrable (fun ω => sample L m D ω x) (upper L b.toNNReal) :=
    (hp.integrable_comp_of_integrable hInt).congr (ae_of_all _ fun ω => by
      simpa only [z, add_neg_cancel, D', Function.comp_apply] using sample_shift L m hm' D ω z x)
  have hev : MeasurePreserving (fun ω : Layers => ω 0) (upper L b.toNNReal) μ :=
    measurePreserving_eval_infinitePi _ 0
  have hgood₀ : ∀ᵐ ω ∂μ, ∃ R, good L n R (fun _ => ω) := by
    have hh : MeasurableSet {ω : Config | ∃ R, good L n R (fun _ => ω)} := by
      apply measurableSet_setOfPred.mpr
      exact Measurable.exists fun R => measurableSet_setOfPred.mp
        ((good_measurable L n R).preimage (Measurable.of_eval fun _ => measurable_id))
    rw [← hev.map_eq, ae_map_iff hev.measurable.aemeasurable hh]
    exact hgood.mono fun ω hw => ⟨_, fun u hu _ => hw u hu 0⟩
  have hfinite : ∀ᵐ ω ∂μ, ∃ S : Finset (Path n), ∀ A ∉ S, ¬valid D ω x A ∨ pathWeight L A = 0 := by
    have hh := (measurePreserving_shiftConfig L b.toNNReal z).quasiMeasurePreserving.ae hgood₀
    filter_upwards [hh] with ω hω
    obtain ⟨R, hR⟩ := hω
    let S := candidates (window L n R) (Auxiliary839.cut D' (shiftConfig z ω)) n
    refine ⟨S.map (pathShift z n).symm.toEmbedding, fun A hA => or_iff_not_imp_left.mpr ?_⟩
    intro hV'
    have hV : valid D ω x A := not_not.mp hV'
    by_contra hw
    have h := (valid_shift D ω z x A).mpr hV
    have hh : valid D' (shiftConfig z ω) 0 (pathShift z n A) := by simpa [D', z] using h
    have hS : pathShift z n A ∈ S :=
      candidate_mem hR (ω := shiftConfig z ω) le_rfl hh (by rwa [pathWeight_shift])
    exact hA (Finset.mem_map.mpr ⟨_, hS, (pathShift z n).symm_apply_apply A⟩)
  have hG (A : Path n) := exterior_integrate L m D A μ (g A) (hg A)
  exact sample_fubini L b m D x _ hs hfinite (fun A => (hG A).1) (fun A => (hG A).2)

end

end Auxiliary843

end Z6
