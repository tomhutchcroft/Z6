module

public import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-! # Additive Fourier marks and exterior attachment rates. -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2966

abbrev Site := Fin 6 → ℤ

theorem mass_smul_fourierMark (θ : UnitAddTorus (Fin 6)) (C : Set Site)
    (hC : C.Finite) :
    ((C.encard : ℝ≥0∞).toReal) • fourierMark θ C = ∑' z : C, mFourier z θ := by
  classical
  by_cases h : C.Nonempty
  · have hc : (C.encard : ℝ≥0∞).toReal ≠ 0 := by
      apply (ENNReal.toReal_pos ?_ ?_).ne'
      · exact_mod_cast h.encard_pos.ne'
      · exact (ENat.toENNReal_lt_top.mpr (Set.encard_lt_top_iff.mpr hC)).ne
    simp only [fourierMark, Complex.real_smul]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_mul]
  · have he : C = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    subst C
    simp [fourierMark]

theorem norm_fourierMark_le_one (θ : UnitAddTorus (Fin 6)) (C : Set Site)
    (hC : C.Finite) : ‖fourierMark θ C‖ ≤ 1 := by
  classical
  let := hC.fintype
  by_cases h : C.Nonempty
  · have hc : 0 < (C.encard : ℝ≥0∞).toReal := by
      rw [hC.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast]
      exact_mod_cast (hC.toFinset_nonempty.mpr h).card_pos
    have hb : ‖∑' z : C, mFourier z θ‖ ≤ (C.encard : ℝ≥0∞).toReal := by
      rw [tsum_fintype, Set.encard_eq_coe_toFinset_card C, ENat.toENNReal_coe,
        ENNReal.toReal_natCast, Set.toFinset_card]
      calc
        ‖∑ z : C, mFourier z θ‖ ≤ ∑ z : C, ‖mFourier z θ‖ := norm_sum_le _ _
        _ ≤ ∑ _z : C, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => Auxiliary23.norm_mFourier_apply_le θ z
        _ = _ := by simp
    rw [← mass_smul_fourierMark θ C hC, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hb
    exact (mul_le_mul_iff_right₀ hc).mp (by simpa using hb)
  · obtain rfl := Set.not_nonempty_iff_eq_empty.mp h
    simp [fourierMark]

theorem mergeRate_as_sum (L : ℕ) (A : Finset Site) (C : Set Site) :
    mergeRate L A C =
      ∑ a ∈ A, ∑' y : Site, C.indicator (fun y => ENNReal.ofReal (interaction L (y - a))) y := by
  classical
  rw [mergeRate, tsum_fintype]
  rw [← Finset.sum_finset_coe (fun a => ∑' y : Site,
    C.indicator (fun y => ENNReal.ofReal (interaction L (y - a))) y) A]
  exact Finset.sum_congr rfl fun a _ =>
    tsum_subtype C (fun y => ENNReal.ofReal (interaction L (y - a)))

theorem mergeRate_measurable (L : ℕ) (A : Finset Site) :
    Measurable (mergeRate L (↑A : Set Site)) := by
  classical
  change Measurable (fun C : Set Site => mergeRate L (↑A : Set Site) C)
  simp_rw [mergeRate_as_sum, Set.indicator_apply]
  exact Finset.measurable_sum _ fun a _ => Measurable.tsum fun y =>
    Measurable.ite (Measurable.setOf (measurable_set_mem y)) measurable_const measurable_const

noncomputable abbrev extRate (L : ℕ) (A : Finset Site) (ω : Bond → Bool) (x : Site) :=
  mergeRate L A (clusterOff A ω x)

theorem exterior_rate_bound (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) :
    (∫⁻ ω, ∑' x : Site, extRate L A ω x ∂percolationMeasure L β) ≤
      A.card * susceptibility L β := by
  classical
  have he (ω : Bond → Bool) : (∑' x : Site, extRate L A ω x) =
      ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C := by
    rw [← Auxiliary57.tsum_exterior_cluster_partition A ω]
    calc
      _ = ∑' x : ↑((↑A : Set Site)ᶜ), extRate L A ω x := by
        rw [tsum_subtype ((↑A : Set Site)ᶜ) (extRate L A ω)]
        exact tsum_congr fun x => by
          by_cases hx : x ∈ A <;> simp [extRate, hx, mergeRate, clusterOff_of_mem]
      _ = _ := tsum_congr fun x => by
        rw [show extRate L A ω x = mergeRate L A (clusterOff A ω x) from rfl,
          clusterOff_of_notMem (show (x : Site) ∉ A from x.2)]
  simp_rw [he]
  rw [Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment]
  exact Auxiliary49.attachMoment_one_le hL β A

abbrev Cfg := Bond → Bool

@[expose] noncomputable def thresholds (L : ℕ) (b : ℝ≥0) (u : Bond → unitInterval) : Cfg :=
  fun e => decide (u e ≤ percolationProfile L b e)

private theorem profile_real (L : ℕ) (b : ℝ≥0) (e : Bond) :
    (percolationProfile L b e : ℝ) =
      1 - Real.exp (-(b * (Bridge.boxKernel L e.1 : ℝ))) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [percolationProfile, Sym2.lift_mk, Bridge.coe_boxKernel_mk]

private theorem profile_mono (L : ℕ) {b c : ℝ≥0} (h : b ≤ c) (e : Bond) :
    percolationProfile L b e ≤ percolationProfile L c e := by
  change (percolationProfile L b e : ℝ) ≤ (percolationProfile L c e : ℝ)
  rw [profile_real, profile_real]
  gcongr

theorem thresholds_mono (L : ℕ) {b c : ℝ≥0} (h : b ≤ c) (u : Bond → unitInterval) :
    thresholds L b u ≤ thresholds L c u := by
  intro e
  exact Bool.le_iff_imp.mpr fun he => by
    simp only [thresholds, decide_eq_true_eq] at he ⊢
    exact he.trans (profile_mono L h e)

private theorem measurable_decide_threshold {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → unitInterval} (hf : Measurable f) (p : unitInterval) :
    Measurable (fun u => decide (f u ≤ p)) := by
  have he : (fun u => decide (f u ≤ p)) = fun u => if f u ≤ p then true else false := by
    funext u
    split_ifs with h <;> simp [h]
  rw [he]
  exact Measurable.ite (measurableSet_le hf measurable_const) measurable_const measurable_const

private theorem thresholds_measurable (L : ℕ) (b : ℝ≥0) :
    Measurable (thresholds L b) :=
  measurable_pi_iff.mpr fun e => measurable_decide_threshold (measurable_pi_apply e) _

noncomputable abbrev clockLaw : Measure (Bond → unitInterval) :=
  Measure.infinitePi (fun _ => (volume : Measure unitInterval))

theorem thresholds_law (L : ℕ) (b : ℝ≥0) :
    MeasurePreserving (thresholds L b) clockLaw (percolationMeasure L b) := by
  classical
  refine ⟨thresholds_measurable L b, ?_⟩
  rw [percolationMeasure_eq_bernoulliPi, bernoulliPi]
  change clockLaw.map (fun u e => decide (u e ≤ percolationProfile L b e)) = _
  rw [Measure.infinitePi_map_pi _ (f := fun e u => decide (u ≤ percolationProfile L b e))]
  · congr 1
    funext e
    apply Measure.ext_of_singleton
    intro k
    have hm : Measurable (fun u : unitInterval => decide (u ≤ percolationProfile L b e)) :=
      measurable_decide_threshold measurable_id _
    rw [Measure.map_apply hm (measurableSet_singleton k)]
    cases k with
    | false =>
      have heq : (fun u : unitInterval => decide (u ≤ percolationProfile L b e)) ⁻¹' {false} =
          Ioi (percolationProfile L b e) := by ext u; simp
      rw [heq, unitInterval.volume_Ioi]
      simp
      rw [← unitInterval.coe_symm_eq]
      change ENNReal.ofReal ((unitInterval.toNNReal (unitInterval.symm
        (percolationProfile L b e)) : ℝ≥0) : ℝ) = _
      exact ENNReal.ofReal_coe_nnreal
    | true =>
      have heq : (fun u : unitInterval => decide (u ≤ percolationProfile L b e)) ⁻¹' {true} =
          Iic (percolationProfile L b e) := by ext u; simp
      rw [heq, unitInterval.volume_Iic]
      simp
      change ENNReal.ofReal ((unitInterval.toNNReal (percolationProfile L b e) : ℝ≥0) : ℝ) = _
      exact ENNReal.ofReal_coe_nnreal
  · exact fun e => (measurable_decide_threshold measurable_id (percolationProfile L b e))

private theorem cluster_eq_of_agree {f g q : Cfg} (hf : f ≤ q) (hg : g ≤ q) (x : Site)
    (h : ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
      f ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
      g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩) :
    cluster f x = cluster g x := by
  have htransfer (f g : Cfg) (hf : f ≤ q)
      (h : ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
        f ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
        g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩) :
      cluster f x ⊆ cluster g x := by
    intro y hy
    change Relation.ReflTransGen _ x y at hy ⊢
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hxa hab ih =>
      have ha : a ∈ cluster q x := isUpperSet_connection x a hf hxa
      have hb : b ∈ cluster q x := isUpperSet_connection x b hf (hxa.tail hab)
      obtain ⟨hne, he⟩ := hab
      exact ih.tail ⟨hne, (h a ha b hb hne).symm.trans he⟩
  exact (htransfer f g hf h).antisymm (htransfer g f hg fun a ha b hb hne =>
    (h a ha b hb hne).symm)

private theorem eventually_cluster_eq {ι : Type*} {l : Filter ι}
    {f : ι → Cfg} {g q : Cfg} (hf : ∀ᶠ i in l, f i ≤ q) (hg : g ≤ q)
    (x : Site) (hfin : (cluster q x).Finite)
    (h : ∀ e : Bond, ∀ᶠ i in l, f i e = g e) :
    ∀ᶠ i in l, cluster (f i) x = cluster g x := by
  classical
  let P : Set (Site × Site) := cluster q x ×ˢ cluster q x
  have hP : P.Finite := hfin.prod hfin
  have hev : ∀ᶠ i in l, ∀ a ∈ cluster q x, ∀ b ∈ cluster q x, ∀ hab : a ≠ b,
      f i ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
      g ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ := by
    have hpoint (p : Site × Site) :
        ∀ᶠ i in l, ∀ hab : p.1 ≠ p.2,
          f i ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hab⟩ =
          g ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hab⟩ := by
      by_cases hne : p.1 ≠ p.2
      · exact (h ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr hne⟩).mono fun _ hi _ => hi
      · exact Eventually.of_forall fun _ hi => (hne hi).elim
    filter_upwards [hP.eventually_all.mpr fun p _ => hpoint p] with i hi a ha b hb hab
    exact hi (a, b) ⟨ha, hb⟩ hab
  filter_upwards [hf, hev] with i hi hi'
  exact cluster_eq_of_agree hi hg x hi'

theorem off_measurable (A : Finset Site) (x : Site) :
    Measurable (fun ω => clusterOff A ω x) := by
  by_cases hx : x ∈ A
  · simp [clusterOff_of_mem hx]
  · simpa only [clusterOff_of_notMem hx] using measurable_clusterOff A x

theorem off_mono (A : Finset Site) (x : Site) :
    Monotone (fun ω => clusterOff A ω x) := by
  by_cases hx : x ∈ A
  · simp only [clusterOff_of_mem hx]
    exact monotone_const
  · simpa only [clusterOff_of_notMem hx] using monotone_clusterOff A x

theorem mergeRate_mono (L : ℕ) (A : Finset Site) :
    Monotone (mergeRate L (↑A : Set Site)) := by
  classical
  intro B C hBC
  change mergeRate L A B ≤ mergeRate L A C
  rw [mergeRate_as_sum, mergeRate_as_sum]
  refine Finset.sum_le_sum fun a _ => tsum_le_tsum fun y => ?_
  change B.indicator _ y ≤ C.indicator _ y
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hBC hy)]
  · simp [hy]

theorem exterior_rate_finite_ae (L : ℕ) (hL : 1 ≤ L) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    ∀ᵐ ω ∂percolationMeasure L t, (∑' x, mergeRate L A (clusterOff A ω x)) < ⊤ := by
  have hm : Measurable (fun ω : Cfg => ∑' x : Site, mergeRate L A (clusterOff A ω x)) :=
    Measurable.tsum fun x => (mergeRate_measurable L A).comp (off_measurable A x)
  exact ae_lt_top' hm.aemeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top ht).ne) (exterior_rate_bound L hL t A))

theorem cluster_finite_ae (L : ℕ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L t, ∀ x : Site, (cluster ω x).Finite := by
  rw [ae_all_iff]
  intro x
  have hm : Measurable (fun ω : Cfg => ((cluster ω x).encard : ℝ≥0∞)) :=
    Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)
  have hc : ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L t =
      susceptibility L t := by
    have h := lintegral_cluster_add L t 0 x (fun C => (C.encard : ℝ≥0∞))
    simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using h
  filter_upwards [ae_lt_top' hm.aemeasurable (hc ▸ (susceptibility_lt_top ht).ne)] with ω hω
  exact Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hω)

private theorem thresholds_eventually_eq_right (L : ℕ) (b : ℝ≥0) (u : Bond → unitInterval)
    (e : Bond) :
    ∀ᶠ c : ℝ in 𝓝[>] (b : ℝ), thresholds L c.toNNReal u e = thresholds L b u e := by
  by_cases h : u e ≤ percolationProfile L b e
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hbc : b ≤ c.toNNReal := (Real.le_toNNReal_iff_coe_le (b.coe_nonneg.trans hc.le)).mpr hc.le
    simp only [thresholds, decide_eq_true h, decide_eq_true (h.trans (profile_mono L hbc e))]
  · have hp : Continuous fun c : ℝ => (percolationProfile L c.toNNReal e : ℝ) := by
      simp_rw [profile_real]
      exact continuous_const.sub (Real.continuous_exp.comp
        (((NNReal.continuous_coe.comp continuous_real_toNNReal).mul continuous_const).neg))
    have hb : (percolationProfile L b e : ℝ) < u e := lt_of_not_ge h
    have hb' : (percolationProfile L ((b : ℝ).toNNReal) e : ℝ) < (u e : ℝ) := by
      rw [Real.toNNReal_coe]
      exact hb
    have he := ((hp.tendsto (b : ℝ)).eventually (gt_mem_nhds hb'))
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with c hc
    have hc' : ¬ u e ≤ percolationProfile L c.toNNReal e := not_le_of_gt hc
    simp [thresholds, h, hc']

private theorem one_sub_exp_div_right (j : ℝ) (b : ℝ) :
    Tendsto (fun c : ℝ => (1 - Real.exp (-((c - b) * j))) / (c - b))
      (𝓝[>] b) (𝓝 j) := by
  let f := fun c : ℝ => 1 - Real.exp (-((c - b) * j))
  have hd : HasDerivAt f j b := by
    have h := ((hasDerivAt_id b).sub_const b).mul_const j
    have h' := h.neg.exp.const_sub 1
    change HasDerivAt f (-(Real.exp (-((b - b) * j)) * -(1 * j))) b at h'
    have he : -(Real.exp (-((b - b) * j)) * -(1 * j)) = j := by simp
    exact h'.congr_deriv he
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show b ∉ Ioi b from lt_irrefl b)).mp
    (hd.hasDerivWithinAt (s := Ioi b))
  have he : slope f b = (fun c => (1 - Real.exp (-((c - b) * j))) / (c - b)) := by
    funext c
    rw [slope_def_field]
    simp [f]
  rwa [he] at h

theorem one_sub_exp_div_bounds {j δ : ℝ} (hj : 0 ≤ j) (hδ : 0 < δ) :
    0 ≤ (1 - Real.exp (-(δ * j))) / δ ∧
      (1 - Real.exp (-(δ * j))) / δ ≤ j := by
  have hp : 0 ≤ δ * j := mul_nonneg hδ.le hj
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))) hδ.le, ?_⟩
  refine (div_le_iff₀ hδ).mpr ?_
  linarith [Real.add_one_le_exp (-(δ * j)), mul_comm j δ]

theorem exterior_quotient_tendsto (L : ℕ) (hL : 1 ≤ L) {b t : ℝ≥0}
    (hbt : b < t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (w : Site → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    Tendsto (fun c : ℝ => ∫ ω, ∑' x,
      ((1 - Real.exp (-((c - b) * (extRate L A ω x).toReal))) / (c - b)) • w x
        ∂percolationMeasure L c.toNNReal)
      (𝓝[>] (b : ℝ))
      (𝓝 (∫ ω, ∑' x, (extRate L A ω x).toReal • w x ∂percolationMeasure L b)) := by
  let H (c : ℝ) (ω : Cfg) (x : Site) :=
    ((1 - Real.exp (-((c - b) * (extRate L A ω x).toReal))) / (c - b)) • w x
  let M (u : Bond → unitInterval) (x : Site) := (extRate L A (thresholds L t u) x).toReal
  have hm (x : Site) : Measurable (fun ω => extRate L A ω x) :=
    (mergeRate_measurable L A).comp (off_measurable A x)
  have hH (c : ℝ) : Measurable (fun ω => ∑' x, H c ω x) := by
    apply Measurable.tsum
    intro x
    exact ((measurable_const.sub ((measurable_const.mul (hm x).ennreal_toReal).neg.exp)).div
      measurable_const).smul measurable_const
  have hlimit : Measurable (fun ω => ∑' x, (extRate L A ω x).toReal • w x) :=
    Measurable.tsum fun x => (hm x).ennreal_toReal.smul measurable_const
  have hcomp (c : ℝ≥0) (F : Cfg → ℂ) (hF : Measurable F) :
      (∫ ω, F ω ∂percolationMeasure L c) = ∫ u, F (thresholds L c u) ∂clockLaw := by
    rw [← (thresholds_law L c).map_eq, integral_map (thresholds_measurable L c).aemeasurable
      hF.aestronglyMeasurable]
  change Tendsto (fun c : ℝ => ∫ ω, ∑' x, H c ω x ∂percolationMeasure L c.toNNReal)
    _ (𝓝 (∫ ω, ∑' x, (extRate L A ω x).toReal • w x ∂percolationMeasure L b))
  simp_rw [hcomp _ _ (hH _), hcomp _ _ hlimit]

  have hc : ∀ᶠ c : ℝ in 𝓝[>] (b : ℝ), c ∈ Ioo (b : ℝ) (t : ℝ) := Ioo_mem_nhdsGT hbt
  have hB : ∀ c ∈ Ioo (b : ℝ) (t : ℝ), ∀ u x,
      ‖H c (thresholds L c.toNNReal u) x‖ ≤ M u x := by
    intro c hc u x
    let r := extRate L A (thresholds L c.toNNReal u) x
    have hj : r ≤ extRate L A (thresholds L t u) x := by
      apply mergeRate_mono L A
      apply off_mono A x
      exact thresholds_mono L (Real.toNNReal_le_iff_le_coe.mpr hc.2.le) u
    have hδ : 0 < c - b := sub_pos.mpr hc.1
    obtain ⟨h₀, h₁⟩ := one_sub_exp_div_bounds (ENNReal.toReal_nonneg (a := r)) hδ
    change ‖((1 - Real.exp (-((c - b) * r.toReal))) / (c - b)) • w x‖ ≤ M u x
    rw [norm_smul, Real.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_right h₀ (hw x)).trans (h₁.trans (ENNReal.toReal_mono
      (Auxiliary57.mergeRate_lt_top L A _).ne hj))
  have hM : Integrable (fun u => ∑' x, M u x) clockLaw := by
    have hmeas : Measurable (fun ω : Cfg => ∑' x : Site, extRate L A ω x) :=
      Measurable.tsum hm
    have hint : (∫⁻ ω, ∑' x, extRate L A ω x ∂percolationMeasure L t) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (susceptibility_lt_top ht).ne) (exterior_rate_bound L hL t A)
    have hi := integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hint
    rw [← (thresholds_law L t).map_eq] at hi
    have h := hi.comp_measurable (thresholds_measurable L t)
    convert h using 1
    funext u
    symm
    apply ENNReal.tsum_toReal_eq
    intro x
    exact (Auxiliary57.mergeRate_lt_top L A _).ne
  have hMfin : ∀ᵐ u ∂clockLaw, Summable (M u) := by
    have hs : ∀ᵐ u ∂clockLaw, (∑' x, extRate L A (thresholds L t u) x) < ⊤ :=
      (thresholds_law L t).quasiMeasurePreserving.ae (exterior_rate_finite_ae L hL ht A)
    filter_upwards [hs] with u hu
    exact ENNReal.summable_toReal hu.ne
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ∑' x, M u x)
  · exact Eventually.of_forall fun c => ((hH c).comp (thresholds_measurable L c.toNNReal)).aestronglyMeasurable
  · filter_upwards [hc] with c hc
    filter_upwards [hMfin] with u hu
    exact (norm_tsum_le_tsum_norm (hu.of_norm_bounded fun x => by
      simpa using hB c hc u x)).trans
      ((hu.of_norm_bounded fun x => by simpa using hB c hc u x).tsum_le_tsum (hB c hc u) hu)
  · exact hM
  · have hs : ∀ᵐ u ∂clockLaw, ∀ x : Site, (cluster (thresholds L t u) x).Finite :=
      (thresholds_law L t).quasiMeasurePreserving.ae (cluster_finite_ae L ht)
    filter_upwards [hs, hMfin] with u hu hu'
    refine tendsto_tsum_of_dominated_convergence hu' (fun x => ?_)
      (hc.mono fun c h => hB c h u)
    have ha : ∀ᶠ c : ℝ in 𝓝[>] (b : ℝ),
        clusterOff A (thresholds L c.toNNReal u) x = clusterOff A (thresholds L b u) x := by
      by_cases hx : x ∈ A
      · exact Eventually.of_forall (fun c => by simp [clusterOff_of_mem hx])
      simp only [clusterOff_of_notMem hx]
      have hle : closeAt A (thresholds L t u) ≤ thresholds L t u := by
        intro e
        unfold closeAt
        split_ifs <;> simp
      have hfin : (cluster (closeAt A (thresholds L t u)) x).Finite :=
        (hu x).subset (fun y hy => isUpperSet_connection x y hle hy)
      refine eventually_cluster_eq (hc.mono fun c hc => monotone_closeAt A
        (thresholds_mono L (Real.toNNReal_le_iff_le_coe.mpr hc.2.le) u))
        (monotone_closeAt A (thresholds_mono L hbt.le u)) x hfin fun e => ?_
      by_cases he : ∃ a ∈ A, a ∈ e.1
      · exact Eventually.of_forall fun c => by simp [closeAt, he]
      · exact (thresholds_eventually_eq_right L b u e).mono fun c h => by simp [closeAt, he, h]
    refine ((one_sub_exp_div_right (extRate L A (thresholds L b u) x).toReal (b : ℝ)).smul
      tendsto_const_nhds).congr' ?_
    exact ha.mono fun c hc => by simp [H, extRate, hc]

theorem norm_exterior_integral_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (w : Site → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (f : ℝ → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ r ≥ 0, 0 ≤ f r ∧ f r ≤ D * r) :
    ‖∫ ω, ∑' x, f (extRate L A ω x).toReal • w x ∂percolationMeasure L b‖ ≤
      D * (A.card * chiReal L b) := by
  let R := fun ω => ∑' x : Site, extRate L A ω x
  have hR : Measurable R := Measurable.tsum fun x =>
    (mergeRate_measurable L A).comp (off_measurable A x)
  have htop := ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card) (susceptibility_lt_top hb).ne
  have hiR := ne_top_of_le_ne_top htop (exterior_rate_bound L hL b A)
  calc
    _ ≤ ∫ ω, D * (R ω).toReal ∂percolationMeasure L b := by
      apply norm_integral_le_of_norm_le
        ((integrable_toReal_of_lintegral_ne_top hR.aemeasurable hiR).const_mul D)
      filter_upwards [exterior_rate_finite_ae L hL hb A] with ω hRω
      have hc (x : Site) : ‖f (extRate L A ω x).toReal • w x‖ ≤ D * (extRate L A ω x).toReal := by
        obtain ⟨h₀, h₁⟩ := hbound (extRate L A ω x).toReal ENNReal.toReal_nonneg
        rw [norm_smul, Real.norm_of_nonneg h₀]
        exact (mul_le_of_le_one_right h₀ (hw x)).trans h₁
      have hsm : Summable fun x => ‖f (extRate L A ω x).toReal • w x‖ :=
        ((ENNReal.summable_toReal hRω.ne).mul_left D).of_norm_bounded fun x => by simpa using hc x
      have hsum : (∑' x : Site, (extRate L A ω x).toReal) = (R ω).toReal :=
        (ENNReal.tsum_toReal_eq (fun x => (Auxiliary57.mergeRate_lt_top L A (clusterOff A ω x)).ne)).symm
      rw [← hsum, ← tsum_mul_left]
      exact (norm_tsum_le_tsum_norm hsm).trans
        (hsm.tsum_le_tsum hc ((ENNReal.summable_toReal hRω.ne).mul_left D))
    _ ≤ D * (A.card * chiReal L b) := by
      rw [integral_const_mul, integral_toReal hR.aemeasurable (ae_lt_top' hR.aemeasurable hiR),
        chiReal_coe, ← ENNReal.toReal_natCast A.card, ← ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono htop (exterior_rate_bound L hL b A)) hD

@[expose] def negSite : Site ≃ Site where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

@[expose] def negBond : Bond ≃ Bond where
  toFun e := ⟨e.1.map negSite, (Sym2.isDiag_map negSite.injective).not.mpr e.2⟩
  invFun e := ⟨e.1.map negSite, (Sym2.isDiag_map negSite.injective).not.mpr e.2⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map, negSite])
  right_inv e := Subtype.ext (by simp [Sym2.map_map, negSite])

noncomputable abbrev negateCfg : Cfg ≃ᵐ Cfg :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) negBond

private theorem negateCfg_edge (ω : Cfg) (a b : Site) (hne : a ≠ b) :
    negateCfg ω ⟨s(-a, -b), Sym2.mk_isDiag_iff.not.mpr (neg_injective.ne hne)⟩ =
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) negBond ω
    ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩

theorem negateCfg_preserving (L : ℕ) (β : ℝ≥0) :
    MeasurePreserving negateCfg (percolationMeasure L β) (percolationMeasure L β) := by
  refine ⟨negateCfg.measurable, ?_⟩
  rw [percolationMeasure_eq_bernoulliPi, bernoulliPi]
  apply Eq.trans _ (Measure.infinitePi_map_piCongrLeft _ negBond)
  congr 1
  exact congrArg Measure.infinitePi (funext fun e => by
    congr 1
    apply Subtype.ext
    rw [profile_real, profile_real]
    obtain ⟨e, -⟩ := e
    induction e using Sym2.ind with
    | _ a b =>
      change 1 - Real.exp (-(β * (Bridge.boxKernel L s(a, b) : ℝ))) =
        1 - Real.exp (-(β * (Bridge.boxKernel L s(-a, -b) : ℝ)))
      rw [Bridge.coe_boxKernel_mk, Bridge.coe_boxKernel_mk,
        show -b - -a = -(b - a) by abel, Bridge.interaction_neg])

theorem negate_cluster (ω : Cfg) (x : Site) :
    cluster (negateCfg ω) (-x) = (fun z : Site => -z) '' cluster ω x := by
  have h (ω : Cfg) (a b : Site) :
      (∃ hab : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true) →
        ∃ hab : -a ≠ -b, negateCfg ω ⟨s(-a, -b), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true := by
    rintro ⟨hne, he⟩
    exact ⟨neg_injective.ne hne, (negateCfg_edge ω a b hne).trans he⟩
  have hin (ω : Cfg) (a b : Site) (hb : b ∈ cluster ω a) :
      -b ∈ cluster (negateCfg ω) (-a) :=
    Relation.ReflTransGen.lift (fun z : Site => -z) (h ω) _ _ hb
  have hinv : negateCfg (negateCfg ω) = ω := by
    funext e
    have happ (η : Cfg) (d : Bond) : negateCfg η (negBond d) = η d :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) negBond η d
    rw [show e = negBond (negBond e) from (negBond.left_inv e).symm,
      happ, happ]
    exact congrArg ω (negBond.left_inv e).symm
  ext y
  constructor
  · intro hy
    exact ⟨-y, by simpa only [hinv, neg_neg] using hin (negateCfg ω) (-x) y hy, neg_neg y⟩
  · rintro ⟨v, hv, rfl⟩
    exact hin ω x v hv

theorem negate_mass (C : Set Site) :
    (((fun z : Site => -z) '' C).encard : ℝ≥0∞) = (C.encard : ℝ≥0∞) := by
  rw [(neg_injective : Function.Injective (fun x : Site => -x)).encard_image]

theorem negate_fourierMark (θ : UnitAddTorus (Fin 6)) (C : Set Site) :
    fourierMark θ ((fun z : Site => -z) '' C) = conj (fourierMark θ C) := by
  rw [fourierMark, negate_mass, fourierMark, map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [Complex.conj_tsum]
  change (∑' x : (negSite '' C), mFourier x θ) = _
  rw [← (negSite.image C).tsum_eq (fun x => mFourier x θ)]
  exact tsum_congr fun _ => mFourier_neg

theorem negate_mergeRate (L : ℕ) (A C : Set Site) :
    mergeRate L ((fun z : Site => -z) '' A) ((fun z : Site => -z) '' C) = mergeRate L A C := by
  change mergeRate L (negSite '' A) (negSite '' C) = _
  unfold mergeRate
  rw [← (negSite.image A).tsum_eq (fun a => ∑' c : (negSite '' C),
    ENNReal.ofReal (interaction L (c - a)))]
  apply tsum_congr
  intro a
  rw [← (negSite.image C).tsum_eq (fun c =>
    ENNReal.ofReal (interaction L (c - (negSite.image A a : Site))))]
  apply tsum_congr
  intro c
  change ENNReal.ofReal (interaction L (-↑c - -↑a)) = _
  rw [neg_sub_neg, ← neg_sub, Bridge.interaction_neg]

theorem negate_closeAt (A : Finset Site) (ω : Cfg) :
    closeAt (A.map negSite.toEmbedding) (negateCfg ω) = negateCfg (closeAt A ω) := by
  classical
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have hn : -a ≠ -b := neg_injective.ne (Sym2.mk_isDiag_iff.not.mp he)
    have hcfg : negateCfg ω ⟨s(a, b), he⟩ =
        ω ⟨s(-a, -b), Sym2.mk_isDiag_iff.not.mpr hn⟩ := by
      simpa only [neg_neg] using negateCfg_edge ω (-a) (-b) hn
    rw [show negateCfg (closeAt A ω) ⟨s(a, b), he⟩ =
        closeAt A ω ⟨s(-a, -b), Sym2.mk_isDiag_iff.not.mpr hn⟩ from by
      simpa only [neg_neg] using negateCfg_edge (closeAt A ω) (-a) (-b) hn]
    have hm (z : Site) : z ∈ A.map negSite.toEmbedding ↔ -z ∈ A := by simp [negSite]
    simp only [closeAt, Sym2.mem_iff, and_or_left, exists_or, exists_eq_right, hm, hcfg]

theorem negate_cfg_seed (A : Finset Site) (ω : Cfg) (x : Site) :
    clusterOff (A.map negSite.toEmbedding) (negateCfg ω) (-x) =
      (fun z : Site => -z) '' clusterOff A ω x := by
  have hmem : -x ∈ A.map negSite.toEmbedding ↔ x ∈ A := Finset.mem_map' negSite.toEmbedding
  by_cases hx : x ∈ A
  · rw [clusterOff_of_mem hx, clusterOff_of_mem (hmem.mpr hx), Set.image_empty]
  · rw [clusterOff_of_notMem hx, clusterOff_of_notMem (mt hmem.mp hx),
      negate_closeAt, negate_cluster]

theorem coe_negate_finset (A : Finset Site) :
    (A.map negSite.toEmbedding : Set Site) = (fun z : Site => -z) '' A := by
  rw [Finset.coe_map]
  rfl

theorem negate_exterior_expectation (L : ℕ) (b : ℝ≥0) (A : Finset Site)
    (θ : UnitAddTorus (Fin 6)) :
    (∫ ω, ∑' x, (extRate L (A.map negSite.toEmbedding) ω x).toReal • mFourier x θ
      ∂percolationMeasure L b) =
      conj (∫ ω, ∑' x, (extRate L A ω x).toReal • mFourier x θ ∂percolationMeasure L b) := by
  rw [← (negateCfg_preserving L b).integral_comp', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Complex.conj_tsum]
  rw [← negSite.tsum_eq (fun x =>
    (extRate L (A.map negSite.toEmbedding) (negateCfg ω) x).toReal • mFourier x θ)]
  apply tsum_congr
  intro x
  change (mergeRate L (A.map negSite.toEmbedding)
    (clusterOff (A.map negSite.toEmbedding) (negateCfg ω) (-x))).toReal • mFourier (-x) θ =
      conj ((extRate L A ω x).toReal • mFourier x θ)
  rw [negate_cfg_seed, coe_negate_finset, negate_mergeRate, mFourier_neg]
  simp [Complex.real_smul]

theorem measurable_later (A : Finset Site) : Measurable (Auxiliary52.later A) :=
  Measurable.of_mem fun x => measurableSet_setOfPred.mp (Auxiliary57.measurableSet_mem_later A x)

private theorem coef_pos (L : ℕ) {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} : 0 < Auxiliary52.coef L s t A := by
  apply ENNReal.div_pos
  · exact (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'
  · exact ENNReal.mul_ne_top (susceptibility_lt_top ht).ne (ENNReal.natCast_ne_top _)

private theorem coef_lt_top (L : ℕ) {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) : Auxiliary52.coef L s t A < ⊤ := by
  have ha : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  exact ENNReal.div_lt_top (susceptibility_lt_top hs).ne
    (mul_ne_zero (zero_lt_one.trans_le (one_le_susceptibility L t)).ne' ha)

theorem seed_mass_finite {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    (∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t) < ⊤ := by
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hr := Auxiliary52.row_finite hs ht hA
  change Auxiliary52.coef L s t A * ((Auxiliary52.shapes L s t A).withDensity Auxiliary52.mass) univ ≠ ⊤ at hr
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_map Bridge.measurable_coe_encard (measurable_later A)] at hr
  apply lt_top_iff_ne_top.mpr
  intro h
  rw [h, ENNReal.mul_top (coef_pos L ht).ne'] at hr
  exact hr rfl

theorem shapes_finite_ae {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    ∀ᵐ C ∂Auxiliary52.shapes L s t A, C.Finite := by
  have h := seed_mass_finite hst ht hA
  rw [← lintegral_map Bridge.measurable_coe_encard (measurable_later A)] at h
  filter_upwards [ae_lt_top' Bridge.measurable_coe_encard.aemeasurable h.ne] with C hC
  exact Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hC)

private theorem shapes_ne_empty_ae (L : ℕ) (s t : ℝ≥0) {A : Finset Site} (hA : A.Nonempty) :
    ∀ᵐ C ∂Auxiliary52.shapes L s t A, C.Nonempty := by
  rw [ae_map_iff (measurable_later A).aemeasurable]
  · obtain ⟨a, ha⟩ := hA
    exact Eventually.of_forall fun q =>
      ⟨a, Set.mem_iUnion₂.mpr ⟨a, ha, mem_cluster_self _ _⟩⟩
  · rw [show {C : Set Site | C.Nonempty} = {∅}ᶜ by ext C; simp [Set.nonempty_iff_ne_empty]]
    exact (measurableSet_singleton _).compl

private theorem lintegral_shape_atoms {μ : Measure (Set Site)}
    (hμ : ∀ᵐ C ∂μ, C.Finite) (F : Set Site → ℝ≥0∞) :
    (∫⁻ C, F C ∂μ) = ∑' B : Finset Site, μ {(B : Set Site)} * F B := by
  let f (B : Finset Site) := ({(B : Set Site)} : Set (Set Site)).indicator (fun _ => F B)
  have he : F =ᵐ[μ] fun C => ∑' B, f B C := by
    filter_upwards [hμ] with C hC
    rw [tsum_eq_single hC.toFinset]
    · simp [f]
    · intro B hB
      exact indicator_of_notMem (fun he => hB (Finset.coe_inj.mp
        ((show C = B from he).symm.trans hC.coe_toFinset.symm))) _
  have hm (B : Finset Site) : Measurable (f B) :=
    measurable_const.indicator (measurableSet_singleton (B : Set Site))
  rw [lintegral_congr_ae he, lintegral_tsum fun B => (hm B).aemeasurable]
  exact tsum_congr fun B => by
    dsimp only [f]
    rw [lintegral_indicator_const (measurableSet_singleton _), mul_comm]

theorem shapes_expand {μ : Measure (Set Site)}
    (hμ : ∀ᵐ C ∂μ, C.Finite) :
    μ = Measure.sum (fun B : Finset Site => μ {(B : Set Site)} • Measure.dirac (B : Set Site)) := by
  ext E hE
  have h := lintegral_shape_atoms hμ (E.indicator (fun _ => 1))
  rw [lintegral_indicator hE, setLIntegral_one] at h
  rw [h, Measure.sum_apply _ hE]
  refine tsum_congr fun B => ?_
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
  rfl

private theorem lintegral_posOp (L : ℕ) (s t : ℝ≥0) (A : Finset Site)
    {f : Set Site → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ C, f C ∂Auxiliary52.row L s t A) = Auxiliary52.posOp L s t f A := by
  change (∫⁻ C, f C ∂(Auxiliary52.coef L s t A • (Auxiliary52.shapes L s t A).withDensity Auxiliary52.mass)) = _
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
    Bridge.measurable_coe_encard hf, smul_eq_mul]
  have hm : Measurable (fun C : Set Site => Auxiliary52.mass C * f C) :=
    Bridge.measurable_coe_encard.mul hf
  change (Auxiliary52.coef L s t A * ∫⁻ C, Auxiliary52.mass C * f C ∂Auxiliary52.shapes L s t A) = _
  rw [lintegral_map hm (measurable_later A)]

theorem row_finite_ae {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    ∀ᵐ C ∂Auxiliary52.row L s t A, C.Finite := by
  apply Measure.smul_absolutelyContinuous.ae_le
  exact (withDensity_absolutelyContinuous _ _).ae_le (shapes_finite_ae hst ht hA)

private theorem row_apply_atom (L : ℕ) (s t : ℝ≥0) (A B : Finset Site) :
    Auxiliary52.row L s t A {(B : Set Site)} =
      Auxiliary52.coef L s t A * (Auxiliary52.shapes L s t A {(B : Set Site)} * B.card) := by
  rw [Auxiliary52.row, smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton]
  simp [Auxiliary52.mass, mul_comm]

theorem shapes_empty (L : ℕ) (s t : ℝ≥0) {A : Finset Site} (hA : A.Nonempty) :
    Auxiliary52.shapes L s t A {∅} = 0 := by
  have h := shapes_ne_empty_ae L s t hA
  simpa only [Set.nonempty_iff_ne_empty, ae_iff, not_not, Set.ofPred_eq_eq_singleton] using h

private theorem coef_comp {L : ℕ} {s b t : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A B : Finset Site}
    (hB : B.Nonempty) :
    Auxiliary52.coef L s b A * (B.card : ℝ≥0∞) * Auxiliary52.coef L b t B = Auxiliary52.coef L s t A := by
  have hc (u : ℝ≥0) : susceptibility L u ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L u)).ne'
  have hB₀ : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  simp only [Auxiliary52.coef, div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (hc b)) (Or.inl (susceptibility_lt_top hb).ne),
    ENNReal.mul_inv (Or.inl (hc t)) (Or.inl (susceptibility_lt_top ht).ne),
    ENNReal.mul_inv (Or.inl (hc t)) (Or.inl (susceptibility_lt_top ht).ne)]
  calc
    _ = susceptibility L s * ((susceptibility L b)⁻¹ * susceptibility L b) *
        ((B.card : ℝ≥0∞)⁻¹ * B.card) * ((susceptibility L t)⁻¹ * (A.card : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel (hc b) (susceptibility_lt_top hb).ne,
        ENNReal.inv_mul_cancel hB₀ (ENNReal.natCast_ne_top _), mul_one, mul_one]

theorem shapes_composition {L : ℕ} {s b t : ℝ≥0}
    (hsb : s ≤ b) (hbt : b ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty)
    (hcomp : ∀ f : Set Site → ℝ≥0∞, Measurable f →
      Auxiliary52.posOp L s b (finLift (Auxiliary52.posOp L b t f)) A = Auxiliary52.posOp L s t f A) :
    Auxiliary52.shapes L s t A =
      Measure.sum (fun B : Finset Site => Auxiliary52.shapes L s b A {(B : Set Site)} • Auxiliary52.shapes L b t B) := by
  have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hsb).trans_lt hb
  have hzero : Auxiliary52.shapes L s b A {((∅ : Finset Site) : Set Site)} = 0 := by simpa using shapes_empty L s b hA
  ext E hE
  let f : Set Site → ℝ≥0∞ := E.indicator (fun C => (Auxiliary52.mass C)⁻¹)
  have hf : Measurable f := Bridge.measurable_coe_encard.inv.indicator hE
  have hrow (l u : ℝ≥0) (B : Finset Site) (hlu : l ≤ u)
      (hu : (u : ℝ≥0∞) < criticalIntensity L) (hB : B.Nonempty) :
      Auxiliary52.posOp L l u f B = Auxiliary52.coef L l u B * Auxiliary52.shapes L l u B E := by
    change Auxiliary52.coef L l u B * (∫⁻ q, Auxiliary52.mass (Auxiliary52.later B q) * f (Auxiliary52.later B q)
      ∂Auxiliary52.seedLaw L l u) = _
    have hm : Measurable (fun C => Auxiliary52.mass C * f C) := Bridge.measurable_coe_encard.mul hf
    rw [← lintegral_map hm (measurable_later B)]
    congr 1
    rw [← setLIntegral_one (s := E), ← lintegral_indicator hE]
    apply lintegral_congr_ae
    filter_upwards [shapes_finite_ae hlu hu hB, shapes_ne_empty_ae L l u hB] with C hfin hn
    have h₀ : (Auxiliary52.mass C) ≠ 0 := by
      change (C.encard : ℝ≥0∞) ≠ 0
      exact_mod_cast hn.encard_pos.ne' 
    have htop := (ENat.toENNReal_lt_top.mpr (Set.encard_lt_top_iff.mpr hfin)).ne
    by_cases hCE : C ∈ E
    · simp only [f, Set.indicator_of_mem hCE]
      exact ENNReal.mul_inv_cancel h₀ htop
    · simp [f, hCE]
  have h := hcomp f hf
  rw [hrow s t A (hsb.trans hbt) ht hA, ← lintegral_posOp L s b A (Auxiliary52.meas_finLift _),
    lintegral_shape_atoms (row_finite_ae hsb hb hA)] at h
  have hterm (B : Finset Site) : Auxiliary52.row L s b A {(B : Set Site)} *
      finLift (Auxiliary52.posOp L b t f) B =
      Auxiliary52.coef L s t A * (Auxiliary52.shapes L s b A {(B : Set Site)} * Auxiliary52.shapes L b t B E) := by
    rw [finLift_coe, row_apply_atom]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp only [hzero, zero_mul, mul_zero]
    rw [hrow b t B hbt ht hB, ← coef_comp hb ht hB (A := A)]
    ac_rfl
  simp_rw [hterm, ENNReal.tsum_mul_left] at h
  rw [Measure.sum_apply _ hE]
  simp only [smul_apply, smul_eq_mul]
  exact ((ENNReal.mul_right_inj (coef_pos L ht (A := A)).ne'
    (coef_lt_top (t := t) L hs hA).ne).mp h).symm

private theorem phi_at_zero {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    phi L b 0 = 1 := by
  have hm (x : Site) : mFourier x (0 : UnitAddTorus (Fin 6)) = 1 := by
    simp [mFourier]
  rw [Auxiliary23.phi_eq_tsum hb 0]
  simp_rw [hm, Complex.one_re, mul_one]
  rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L b), tsum_twoPoint, ← chiReal_coe]
  exact div_self (chiReal_pos (by simpa using hb)).ne'

theorem flow_nonzero {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (h : timeDeriv L (fun c : ℝ => phi L c.toNNReal 0) b =
      ((markRayleigh L b 0).re - 1) * phi L b 0) :
    flowG L b * chiReal L b ≠ 0 := by
  intro hzero
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hG : flowG L b = 0 := (mul_eq_zero.mp hzero).resolve_right (chiReal_pos hb').ne'
  have hT : contactOperator L b (fourierMark 0) = 0 := by
    ext C
    simp [contactOperator, hG, finLift]
  rw [timeDeriv_eq _ b.coe_nonneg hb', hzero, div_zero] at h
  simp [markRayleigh, hT, volumeBiasedComplex, phi_at_zero hb] at h

theorem chi_derivative {L : ℕ} {b : ℝ≥0}
    (h : flowG L b * chiReal L b ≠ 0) :
    HasDerivWithinAt (chiReal L) ((flowG L b * chiReal L b) * chiReal L b) (Ici 0) b := by
  have hχ : chiReal L b ≠ 0 := fun hχ => h (by simp [hχ])
  have hd : derivWithin (chiReal L) (Ici 0) (b : ℝ) ≠ 0 := by
    intro hd
    exact h (by simp [flowG, hd])
  refine (differentiableWithinAt_of_derivWithin_ne_zero hd).hasDerivWithinAt.congr_deriv ?_
  rw [flowG]
  field_simp

theorem intervalIntegrable_of_rightDerivative {a b : ℝ} (hab : a ≤ b) (F J : ℝ → ℂ)
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt F (J x) (Ioi x) x)
    (C : ℝ) (hC : ∀ x ∈ Ioo a b, ‖J x‖ ≤ C) : IntervalIntegrable J volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have he : J =ᵐ[volume.restrict (Ioo a b)] fun x => derivWithin F (Ioi x) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hd x hx).derivWithin (uniqueDiffWithinAt_Ioi x) |>.symm
  have hm : AEStronglyMeasurable J (volume.restrict (Ioo a b)) :=
    (measurable_derivWithin_Ioi F).aestronglyMeasurable.congr he.symm
  exact (integrable_const C).mono' hm ((ae_restrict_mem measurableSet_Ioo).mono hC)

end Auxiliary2966

end Z6
