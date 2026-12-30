module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.MarkedAttachmentMeansAux

import Z6.Evolution.FutureFourierMarkTransportAux

/-! # Fourier mark transport -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2966

private theorem fourier_factor_derivative {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hG : flowG L β * chiReal L β ≠ 0)
    (hd : DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Ici 0) (β : ℝ))
    (he : timeDeriv L (fun b : ℝ => phi L b.toNNReal θ) β =
      ((markRayleigh L β θ).re - 1) * phi L β θ) :
    HasDerivWithinAt (fun b : ℝ => phi L b.toNNReal θ)
      ((flowG L β * chiReal L β) * ((markRayleigh L β θ).re - 1) * phi L β θ)
      (Ici 0) (β : ℝ) := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  rw [timeDeriv_eq _ β.coe_nonneg hb] at he
  have hd' := (div_eq_iff hG).mp he
  exact hd.hasDerivWithinAt.congr_deriv (by rw [hd']; ring)

private noncomputable abbrev markedMass (θ : UnitAddTorus (Fin 6)) (C : Set Site) :=
  (Auxiliary52.mass C).toReal • fourierMark θ C

private noncomputable abbrev rawMark (L : ℕ) (s t : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :=
  ∫ C, markedMass θ C ∂Auxiliary52.shapes L s t A

private theorem ae_measurable_of_finite {μ : Measure (Set Site)} (hf : ∀ᵐ C ∂μ, C.Finite)
    (f : Set Site → ℂ) : AEStronglyMeasurable f μ := by
  refine (Auxiliary52.meas_finLift (fun B => f B)).aestronglyMeasurable.congr ?_
  filter_upwards [hf] with C hC
  rw [← hC.coe_toFinset, finLift_coe]

private theorem shape_integral_eq_seed {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (f : Set Site → ℂ) :
    (∫ C, f C ∂Auxiliary52.shapes L s t A) = ∫ q, f (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t :=
  integral_map (measurable_later A).aemeasurable (ae_measurable_of_finite (shapes_finite_ae hst ht hA) f)

private theorem integrable_mass_shapes {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    Integrable (fun C : Set Site => (Auxiliary52.mass C).toReal) (Auxiliary52.shapes L s t A) := by
  apply integrable_toReal_of_lintegral_ne_top Bridge.measurable_coe_encard.aemeasurable
  rw [lintegral_map Bridge.measurable_coe_encard (measurable_later A)]
  exact (seed_mass_finite hst ht hA).ne

private theorem integrable_weighted {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (f : Set Site → ℂ) (M : ℝ) (hM : ∀ C, C.Finite → ‖f C‖ ≤ M) :
    Integrable (fun C => (Auxiliary52.mass C).toReal • f C) (Auxiliary52.shapes L s t A) := by
  have hf := shapes_finite_ae hst ht hA
  refine ((integrable_mass_shapes hst ht hA).const_mul M).mono'
    (ae_measurable_of_finite hf _) ?_
  filter_upwards [hf] with C hC
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM C hC) ENNReal.toReal_nonneg

private theorem integrable_markedMass {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (θ : UnitAddTorus (Fin 6)) :
    Integrable (markedMass θ) (Auxiliary52.shapes L s t A) :=
  integrable_weighted hst ht hA _ 1 (norm_fourierMark_le_one θ)

private theorem summable_shape_mass {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    Summable (fun B : Finset Site => (Auxiliary52.shapes L s t A {(B : Set Site)}).toReal * (B.card : ℝ)) := by
  have h := integrable_mass_shapes hst ht hA
  rw [shapes_expand (shapes_finite_ae hst ht hA)] at h
  simpa only [Auxiliary52.mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Real.norm_natCast] using h.summable_of_dirac

private theorem rawMark_step {L : ℕ} {s b t : ℝ≥0}
    (hsb : s ≤ b) (hbt : b ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) (θ : UnitAddTorus (Fin 6))
    (hcomp : ∀ f : Set Site → ℝ≥0∞, Measurable f →
      Auxiliary52.posOp L s b (finLift (Auxiliary52.posOp L b t f)) A = Auxiliary52.posOp L s t f A) :
    rawMark L s t θ A - rawMark L s b θ A = ∑' B : Finset Site,
      (Auxiliary52.shapes L s b A {(B : Set Site)}).toReal • (rawMark L b t θ B - markedMass θ B) := by
  have hb := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have h₁ := integrable_markedMass (hsb.trans hbt) ht hA θ
  have h₂ := integrable_markedMass hsb hb hA θ
  have hts := shapes_composition hsb hbt ht hA hcomp
  have hbs := shapes_expand (shapes_finite_ae hsb hb hA)
  rw [hts] at h₁
  rw [hbs] at h₂
  have h₁' := hasSum_integral_measure h₁
  have h₂' := hasSum_integral_measure h₂
  rw [← hts] at h₁'
  rw [← hbs] at h₂'
  simp only [integral_smul_measure, integral_dirac (f := markedMass θ)] at h₁' h₂'
  exact ((h₁'.sub h₂').congr_fun fun B => smul_sub _ _ _).tsum_eq.symm

noncomputable abbrev hitWeight (δ r : ℝ) := 1 - Real.exp (-(δ * r))

private noncomputable abbrev rawGain (L : ℕ) (b : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :=
  ∫ ω, ∑' x, (extRate L A ω x).toReal • mFourier x θ ∂percolationMeasure L b

private theorem hitWeight_bounds {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    0 ≤ hitWeight δ r ∧ hitWeight δ r ≤ δ * r := by
  have h := mul_nonneg hδ hr
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)),
    by dsimp only [hitWeight]; linarith [Real.add_one_le_exp (-(δ * r))]⟩

private theorem weighted_exterior_partition {L : ℕ} {A : Finset Site} {ω : Cfg}
    (θ : UnitAddTorus (Fin 6)) (hfin : ∀ C : clustersOff A ω, (C : Set Site).Finite)
    (hR : (∑' x, extRate L A ω x) < ⊤) (f : ℝ → ℝ) {K : ℝ}
    (hf : ∀ r ≥ 0, 0 ≤ f r ∧ f r ≤ K * r) :
    (∑' C : clustersOff A ω, f (mergeRate L A C.1).toReal • (∑' z : C.1, mFourier z θ)) =
      ∑' x, f (extRate L A ω x).toReal • mFourier x θ := by
  classical
  have h₀ : f 0 = 0 := le_antisymm (by simpa using (hf 0 le_rfl).2) (hf 0 le_rfl).1
  have hi : Summable (fun x : Site => f (extRate L A ω x).toReal • mFourier x θ) := by
    apply ((ENNReal.summable_toReal hR.ne).mul_left K).of_norm_bounded
    intro x
    have h := hf (extRate L A ω x).toReal ENNReal.toReal_nonneg
    rw [norm_smul, Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_right h.1 (Auxiliary23.norm_mFourier_apply_le θ x)).trans h.2
  have hs := Auxiliary57.exterior_complex_partition A ω
    (fun C => f (mergeRate L A C).toReal) (fun x => mFourier x θ) hfin
    (by
      convert hi.subtype (fun x => x ∉ A) using 1
      funext x
      rw [Function.comp_apply, show extRate L A ω x = mergeRate L A (clusterOff A ω x) from rfl,
        clusterOff_of_notMem x.2])
  rw [hs.2.2]
  calc
    _ = ∑' x : ↑((↑A : Set Site)ᶜ), f (extRate L A ω x).toReal • mFourier x θ := by
      apply tsum_congr
      intro x
      rw [show extRate L A ω x = mergeRate L A (clusterOff A ω x) from rfl,
        clusterOff_of_notMem (show (x : Site) ∉ A from x.2)]
    _ = _ := by
      rw [tsum_subtype ((↑A : Set Site)ᶜ) (fun x => f (extRate L A ω x).toReal • mFourier x θ)]
      exact tsum_congr fun x => by
        by_cases hx : x ∈ A <;> simp [extRate, hx, clusterOff_of_mem, mergeRate, h₀]

private theorem rawMark_exterior {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (θ : UnitAddTorus (Fin 6)) :
    rawMark L b c θ A - markedMass θ A =
      ∫ ω, ∑' x, hitWeight ((c : ℝ) - b) (extRate L A ω x).toReal • mFourier x θ
        ∂percolationMeasure L c := by
  have hm := seed_mass_finite hbc hc hA
  have haw : ∀ᵐ q ∂Auxiliary52.seedLaw L b c, (Auxiliary52.later A q).Finite := by
    have hmeas : Measurable (fun q => Auxiliary52.mass (Auxiliary52.later A q)) :=
      Bridge.measurable_coe_encard.comp (measurable_later A)
    filter_upwards [ae_lt_top' hmeas.aemeasurable hm.ne] with q hq
    exact Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hq)
  have hmark (x : Site) : ‖mFourier x θ‖ₑ = 1 := by
    rw [← ofReal_norm]
    simp [mFourier, fourier_apply, norm_prod]
  have hcarrier : (∫⁻ q, ∑' x : Auxiliary52.later A q, ‖mFourier x θ‖ₑ ∂Auxiliary52.seedLaw L b c) < ⊤ := by
    simpa only [hmark, ENNReal.tsum_set_one] using hm
  have h := (Auxiliary57.complex_exterior_formula hc A (fun x => mFourier x θ) hcarrier).2.2.2.2
  rw [show rawMark L b c θ A = _ from shape_integral_eq_seed hbc hc hA (markedMass θ), integral_congr_ae
    (haw.mono fun q hq => mass_smul_fourierMark θ _ hq)]
  simp only [Auxiliary52.later]
  have hA' : (∑ x ∈ A, mFourier x θ) = markedMass θ A := by
    change _ = (((A : Set Site).encard : ℝ≥0∞).toReal) • fourierMark θ A
    rw [mass_smul_fourierMark θ _ A.finite_toSet, tsum_fintype]
    exact (Finset.sum_finset_coe (fun x => mFourier x θ) A).symm
  rw [h, hA', add_sub_cancel_left]
  apply integral_congr_ae
  filter_upwards [Auxiliary57.ae_exterior_clusters_finite hc A, exterior_rate_finite_ae L hL hc A] with ω hfin hr
  simp only [NNReal.coe_sub hbc]
  change (∑' C : clustersOff A ω,
    (ENNReal.ofReal (hitWeight ((c : ℝ) - b) (mergeRate L A C.1).toReal)).toReal •
      (∑' z : C.1, mFourier z θ)) = _
  have hd : 0 ≤ (c : ℝ) - b := sub_nonneg.mpr hbc
  simp_rw [ENNReal.toReal_ofReal (hitWeight_bounds hd ENNReal.toReal_nonneg).1]
  exact weighted_exterior_partition θ hfin hr (hitWeight ((c : ℝ) - b))
    (fun _ => hitWeight_bounds hd)

private theorem local_mark_slope {L : ℕ} (hL : 1 ≤ L) {b t : ℝ≥0} (hbt : b < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {B : Finset Site} (hB : B.Nonempty)
    (θ : UnitAddTorus (Fin 6)) :
    Tendsto (fun c : ℝ => (c - b)⁻¹ • (rawMark L b c.toNNReal θ B - markedMass θ B))
      (𝓝[>] (b : ℝ)) (𝓝 (rawGain L b θ B)) := by
  refine (exterior_quotient_tendsto L hL hbt ht B (fun x => mFourier x θ)
    (Auxiliary23.norm_mFourier_apply_le θ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (b : ℝ) < t from hbt)] with c hc
  have hc₀ : 0 ≤ c := b.coe_nonneg.trans hc.1.le
  have hbc : b ≤ c.toNNReal := (Real.le_toNNReal_iff_coe_le hc₀).mpr hc.1.le
  have hc' : (c.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hc.2.le)).trans_lt ht
  rw [rawMark_exterior hL hbc hc' hB θ, Real.coe_toNNReal _ hc₀, ← integral_smul]
  apply integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Complex.real_smul, ← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [div_eq_inv_mul, Complex.ofReal_mul, mul_assoc]

private theorem local_mark_increment_bound {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {B : Finset Site} (hB : B.Nonempty)
    (θ : UnitAddTorus (Fin 6)) :
    ‖rawMark L b c θ B - markedMass θ B‖ ≤ ((c : ℝ) - b) * (B.card * chiReal L c) := by
  rw [rawMark_exterior hL hbc hc hB θ]
  exact norm_exterior_integral_le hL hc B _ (Auxiliary23.norm_mFourier_apply_le θ) _
    (sub_nonneg.mpr hbc) (fun _ => hitWeight_bounds (sub_nonneg.mpr hbc))

private theorem rawMark_derivative {L : ℕ} (hL : 1 ≤ L) {s b t : ℝ≥0} (hsb : s ≤ b) (hbt : b < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (θ : UnitAddTorus (Fin 6))
    (hcomp : ∀ c : ℝ≥0, b ≤ c → (c : ℝ≥0∞) < criticalIntensity L →
      ∀ f : Set Site → ℝ≥0∞, Measurable f →
        Auxiliary52.posOp L s b (finLift (Auxiliary52.posOp L b c f)) A = Auxiliary52.posOp L s c f A) :
    HasDerivWithinAt (fun c : ℝ => rawMark L s c.toNNReal θ A)
      (∑' B : Finset Site, (Auxiliary52.shapes L s b A {(B : Set Site)}).toReal • rawGain L b θ B)
      (Ioi (b : ℝ)) (b : ℝ) := by
  let p (B : Finset Site) := (Auxiliary52.shapes L s b A {(B : Set Site)}).toReal
  have hb := (ENNReal.coe_le_coe.mpr hbt.le).trans_lt ht
  have hzero : p ∅ = 0 := by simp [p, shapes_empty L s b hA]
  have hsum := (summable_shape_mass hsb hb hA).mul_right (chiReal L t)
  have hevent : ∀ᶠ c : ℝ in 𝓝[>] (b : ℝ), c ∈ Ioo (b : ℝ) (t : ℝ) :=
    Ioo_mem_nhdsGT (show (b : ℝ) < t from hbt)
  have hsmall (c : ℝ) (hc : c ∈ Ioo (b : ℝ) t) :
      b < c.toNNReal ∧ c.toNNReal ≤ t ∧ (c.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    have h₀ : c.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hc.2.le
    exact ⟨Real.lt_toNNReal_iff_coe_lt.mpr hc.1, h₀, (ENNReal.coe_le_coe.mpr h₀).trans_lt ht⟩
  have hpt (B : Finset Site) :
      Tendsto (fun c : ℝ => p B • ((c - b)⁻¹ • (rawMark L b c.toNNReal θ B - markedMass θ B)))
        (𝓝[>] (b : ℝ)) (𝓝 (p B • rawGain L b θ B)) := by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simpa only [hzero, zero_smul] using tendsto_const_nhds
    · exact tendsto_const_nhds.smul (local_mark_slope hL hbt ht hB θ)
  have h := tendsto_tsum_of_dominated_convergence hsum hpt (hevent.mono fun c hc B => by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [hzero]
    obtain ⟨hbc, hct, hcrit⟩ := hsmall c hc
    have hχ : chiReal L c.toNNReal ≤ chiReal L t := by
      rw [chiReal_coe, chiReal_coe]
      exact ENNReal.toReal_mono (susceptibility_lt_top ht).ne (susceptibility_mono L hct)
    have h₀ := b.coe_nonneg.trans hc.1.le
    have hbound := local_mark_increment_bound hL hbc.le hcrit hB θ
    rw [show (c.toNNReal : ℝ) - b = c - b by rw [Real.coe_toNNReal _ h₀]] at hbound
    have hq : ‖(c - b)⁻¹ • (rawMark L b c.toNNReal θ B - markedMass θ B)‖ ≤
        B.card * chiReal L c.toNNReal := by
      rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hc.1.le)),
        ← div_eq_inv_mul, div_le_iff₀' (sub_pos.mpr hc.1)]
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ p B from ENNReal.toReal_nonneg), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq.trans (by gcongr)) ENNReal.toReal_nonneg)
  apply (hasDerivWithinAt_iff_tendsto_slope' (show (b : ℝ) ∉ Ioi (b : ℝ) from lt_irrefl _)).mpr
  refine h.congr' ?_
  filter_upwards [hevent] with c hc
  obtain ⟨hbc, -, hcrit⟩ := hsmall c hc
  rw [slope_def_module, Real.toNNReal_coe, rawMark_step hsb hbc.le hcrit hA θ (hcomp _ hbc.le hcrit)]
  simp only [Complex.real_smul, ← tsum_mul_left, mul_left_comm, p]

private theorem shape_mass_eq {L : ℕ} {s b : ℝ≥0} (hsb : s ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    (∑' B : Finset Site, (Auxiliary52.shapes L s b A {(B : Set Site)}).toReal * (B.card : ℝ)) =
      (seedSpatialMoment L s b 0 A).toReal * (chiReal L b * A.card / chiReal L s) := by
  have hi := integrable_mass_shapes hsb hb hA
  have hmass : (∫ C : Set Site, (Auxiliary52.mass C).toReal ∂Auxiliary52.shapes L s b A) =
      (∑' B : Finset Site, (Auxiliary52.shapes L s b A {(B : Set Site)}).toReal * (B.card : ℝ)) := by
    have heq := shapes_expand (shapes_finite_ae hsb hb hA)
    rw [heq] at hi
    conv_lhs => rw [heq]
    simpa [Auxiliary52.mass, smul_eq_mul, Set.encard_coe_eq_coe_finsetCard] using
      (hasSum_integral_measure hi).tsum_eq.symm
  have h := congrArg ENNReal.toReal (Auxiliary52.row_total L s b hA)
  change (Auxiliary52.coef L s b A * ((Auxiliary52.shapes L s b A).withDensity Auxiliary52.mass) univ).toReal = _ at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.toReal_mul] at h
  have hm : ∀ᵐ C ∂Auxiliary52.shapes L s b A, Auxiliary52.mass C < ⊤ :=
    (shapes_finite_ae hsb hb hA).mono fun C hC => ENat.toENNReal_lt_top.mpr
      (Set.encard_lt_top_iff.mpr hC)
  rw [← integral_toReal Bridge.measurable_coe_encard.aemeasurable hm, hmass] at h
  have hs := (ENNReal.coe_le_coe.mpr hsb).trans_lt hb
  have hs₀ := (chiReal_pos (by simpa using hs : ENNReal.ofReal (s : ℝ) < criticalIntensity L)).ne'
  have hb₀ := (chiReal_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)).ne'
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp only [Auxiliary52.coef, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← chiReal_coe] at h
  field_simp at h ⊢
  nlinarith only [h]

private theorem rawMark_step_bound {L : ℕ} (hL : 1 ≤ L) {s b c t : ℝ≥0}
    (hsb : s ≤ b) (hbc : b < c) (hct : c ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) (θ : UnitAddTorus (Fin 6)) {M : ℝ}
    (hM : (seedSpatialMoment L s b 0 A).toReal ≤ M)
    (hcomp : ∀ f : Set Site → ℝ≥0∞, Measurable f →
      Auxiliary52.posOp L s b (finLift (Auxiliary52.posOp L b c f)) A = Auxiliary52.posOp L s c f A) :
    ‖rawMark L s c θ A - rawMark L s b θ A‖ ≤
      (chiReal L t * (M * (chiReal L t * A.card / chiReal L s))) * ((c : ℝ) - b) := by
  let K := ((c : ℝ) - b) * chiReal L t
  let p (B : Finset Site) := (Auxiliary52.shapes L s b A {(B : Set Site)}).toReal
  have hc := (ENNReal.coe_le_coe.mpr hct).trans_lt ht
  have hb := (ENNReal.coe_le_coe.mpr hbc.le).trans_lt hc
  have hχle (q : ℝ≥0) (hq : q ≤ t) : chiReal L q ≤ chiReal L t := by
    rw [chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top ht).ne (susceptibility_mono L hq)
  have hδ : 0 ≤ (c : ℝ) - b := sub_nonneg.mpr hbc.le
  have hpos (q : ℝ≥0) (hq : q ≤ t) : 0 ≤ chiReal L q :=
    (chiReal_pos (by simpa using (ENNReal.coe_le_coe.mpr hq).trans_lt ht :
      ENNReal.ofReal (q : ℝ) < criticalIntensity L)).le
  have hle (B : Finset Site) : ‖p B • (rawMark L b c θ B - markedMass θ B)‖ ≤ K * (p B * B.card) := by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [p, shapes_empty L s b hA]
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ p B from ENNReal.toReal_nonneg), mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact (local_mark_increment_bound hL hbc.le hc hB θ).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hχle _ hct) (Nat.cast_nonneg _)) hδ).trans_eq
        (by dsimp [K]; ring))
  have hsum := (summable_shape_mass hsb hb hA).mul_left K
  have hnorm : Summable (fun B => ‖p B • (rawMark L b c θ B - markedMass θ B)‖) :=
    hsum.of_norm_bounded fun B => by simpa only [norm_norm] using hle B
  rw [rawMark_step hsb hbc.le hc hA θ hcomp]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hle hsum).trans ?_)
  rw [tsum_mul_left, shape_mass_eq hsb hb hA]
  calc
    _ ≤ K * (M * (chiReal L t * A.card / chiReal L s)) := by
      have hM₀ := ENNReal.toReal_nonneg.trans hM
      gcongr <;> first | exact hχle b (hbc.le.trans hct) |
        positivity [hpos s (hsb.trans (hbc.le.trans hct)), hpos b (hbc.le.trans hct), hpos t le_rfl]
    _ = _ := by dsimp [K]; ring

private theorem contact_of_gain {L : ℕ} {b : ℝ≥0} {B : Finset Site}
    (θ : UnitAddTorus (Fin 6)) (hB : B.Nonempty) (hJac : flowG L b * chiReal L b ≠ 0)
    (he : rawGain L b θ B = ∫ ω, ∑' C : clustersOff B ω,
      ((Auxiliary52.mass C.1).toReal : ℂ) * ((mergeRate L B C.1).toReal : ℂ) * fourierMark θ C.1
        ∂percolationMeasure L b) :
    (flowG L b * chiReal L b * B.card) • contactOperator L b (fourierMark θ) B =
      rawGain L b θ B := by
  have hcard : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  rw [contactOperator, finLift_coe, he, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hJac hcard)), one_mul]

private theorem rayleigh_real {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hJac : flowG L b * chiReal L b ≠ 0)
    (hT : ∀ B : Finset Site, B.Nonempty →
      (flowG L b * chiReal L b * B.card) • contactOperator L b (fourierMark θ) B = rawGain L b θ B) :
    ((markRayleigh L b θ).re : ℂ) = markRayleigh L b θ := by
  apply Complex.conj_eq_iff_re.mp
  rw [markRayleigh, volumeBiasedComplex, map_div₀, map_div₀, Complex.conj_ofReal,
    Complex.conj_ofReal, ← integral_conj, ← (negateCfg_preserving L b).integral_comp']
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [cluster_finite_ae L hb] with ω hω
  let C := cluster ω 0
  let B := (hω 0).toFinset
  have hB : (B : Set Site) = C := (hω 0).coe_toFinset
  have hn : B.Nonempty := ⟨0, Finset.mem_coe.mp (hB ▸ mem_cluster_self ω 0)⟩
  have he : cluster (negateCfg ω) 0 = (fun z : Site => -z) '' C := by
    simpa only [neg_zero] using negate_cluster ω 0
  have hTneg : contactOperator L b (fourierMark θ) ((fun z : Site => -z) '' C) =
      conj (contactOperator L b (fourierMark θ) C) := by
    rw [← hB, ← coe_negate_finset B]
    have H := hT (B.map negSite.toEmbedding) (hn.map)
    dsimp only [rawGain] at H
    rw [Finset.card_map, negate_exterior_expectation] at H
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero hJac (Nat.cast_ne_zero.mpr hn.card_ne_zero)))
    rw [← Complex.real_smul, H]
    change conj (rawGain L b θ B) = _
    rw [← hT B hn, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [he, negate_mass, negate_fourierMark, hTneg]
  simp
  rfl

private theorem scaled_contact_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hT : ∀ B : Finset Site, B.Nonempty →
      (flowG L b * chiReal L b * B.card) • contactOperator L b (fourierMark θ) B = rawGain L b θ B)
    (C : Set Site) (hC : C.Finite) :
    ‖(flowG L b * chiReal L b) • contactOperator L b (fourierMark θ) C‖ ≤ chiReal L b := by
  rw [← hC.coe_toFinset]
  rcases hC.toFinset.eq_empty_or_nonempty with h | h
  · rw [h]
    have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
    rw [contactOperator, finLift_coe]
    simpa only [Finset.card_empty, Nat.cast_zero, mul_zero, Complex.ofReal_zero, inv_zero, zero_mul,
      smul_zero, norm_zero] using hχ.le
  have hbound := norm_exterior_integral_le hL hb hC.toFinset (fun x => mFourier x θ)
    (Auxiliary23.norm_mFourier_apply_le θ) id zero_le_one (D := 1) (by simp)
  change ‖rawGain L b θ hC.toFinset‖ ≤ 1 * _ at hbound
  rw [← hT hC.toFinset h, mul_comm (flowG L b * chiReal L b), ← smul_smul, norm_smul,
    Real.norm_natCast, one_mul] at hbound
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast h.card_pos)).mp hbound

private theorem scaled_rayleigh_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hphi : 0 < phi L b θ)
    (hT : ∀ C : Set Site, C.Finite →
      ‖(flowG L b * chiReal L b) • contactOperator L b (fourierMark θ) C‖ ≤ chiReal L b) :
    ‖(flowG L b * chiReal L b) • markRayleigh L b θ‖ ≤ chiReal L b / phi L b θ := by
  let a (ω : Cfg) := ((cluster ω (0 : Site)).encard : ℝ≥0∞)
  have hi := Auxiliary49.integrable_root_card hb
  have hχ : (∫ ω, (a ω).toReal ∂percolationMeasure L b) = chiReal L b := by
    rw [integral_toReal measurable_encard_cluster.aemeasurable
      ((ae_encard_cluster_ne_top hb).mono fun ω h => h.lt_top), chiReal_coe]
    rfl
  let F (ω : Cfg) := (a ω).toReal • (conj (fourierMark θ (cluster ω 0)) *
    ((flowG L b * chiReal L b) • contactOperator L b (fourierMark θ) (cluster ω 0)))
  have hbound : ‖∫ ω, F ω ∂percolationMeasure L b‖ ≤ chiReal L b * chiReal L b := by
    nth_rw 2 [← hχ]
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul _)
    filter_upwards [cluster_finite_ae L hb] with ω hω
    rw [show ‖F ω‖ = _ from rfl, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_fourierMark_le_one θ _ (hω 0))).trans (hT _ (hω 0))) ENNReal.toReal_nonneg).trans_eq
      (mul_comm _ _)
  have hb₀ := chiReal_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  rw [markRayleigh, volumeBiasedComplex, Complex.real_smul, ← mul_div_assoc, ← mul_div_assoc,
    ← integral_const_mul]
  have hF : (fun ω : Cfg => (↑(flowG L b * chiReal L b) : ℂ) *
      (↑(a ω).toReal * (conj (fourierMark θ (cluster ω 0)) *
        contactOperator L b (fourierMark θ) (cluster ω 0)))) = F := by
    funext ω
    simp only [F, Complex.real_smul]
    ring
  change ‖(∫ ω, (↑(flowG L b * chiReal L b) : ℂ) *
      (↑(a ω).toReal * (conj (fourierMark θ (cluster ω 0)) *
        contactOperator L b (fourierMark θ) (cluster ω 0))) ∂percolationMeasure L b) /
      (chiReal L b : ℂ) / (phi L b θ : ℂ)‖ ≤ _
  rw [hF, norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb₀.le,
    Real.norm_of_nonneg hphi.le]
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hbound hb₀.le) hphi.le).trans_eq
    (by rw [mul_div_cancel_right₀ _ hb₀.ne'])

private theorem bounded_seed_operator {L : ℕ} {s b : ℝ≥0} (hsb : s ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (f : Set Site → ℂ) (M : ℝ) (hM : ∀ C, C.Finite → ‖f C‖ ≤ M) :
    Integrable f (Auxiliary52.row L s b A) ∧
      ‖Auxiliary52.cOp L s b f A‖ ≤ (seedSpatialMoment L s b 0 A).toReal * M := by
  let : IsFiniteMeasure (Auxiliary52.row L s b A) :=
    ⟨lt_top_iff_ne_top.mpr (Auxiliary52.row_finite ((ENNReal.coe_le_coe.mpr hsb).trans_lt hb) hb hA)⟩
  have hf := row_finite_ae hsb hb hA
  have h := hf.mono fun C hC => hM C hC
  exact ⟨(integrable_const M).mono' (ae_measurable_of_finite hf f) h,
    by rw [Auxiliary52.cOp_row L s b hb hA, ← Auxiliary52.row_total L s b hA]; simpa [Measure.real, mul_comm] using norm_integral_le_of_norm_le_const h⟩

private theorem unscale_bound {d M : ℝ} {z : ℂ} (hd : d ≠ 0) (h : ‖d • z‖ ≤ M) :
    ‖z‖ ≤ M / ‖d‖ := by
  rwa [norm_smul, mul_comm, ← le_div_iff₀ (norm_pos_iff.mpr hd)] at h

private theorem cOp_as_shape_integral {L : ℕ} {s b : ℝ≥0} (hsb : s ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (f : Set Site → ℂ) :
    Auxiliary52.cOp L s b f A = (chiReal L s / (chiReal L b * A.card)) •
      ∫ C, (Auxiliary52.mass C).toReal • f C ∂Auxiliary52.shapes L s b A := by
  change (chiReal L s / (chiReal L b * A.card)) •
    (∫ q, (Auxiliary52.mass (Auxiliary52.later A q)).toReal • f (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s b) = _
  rw [shape_integral_eq_seed hsb hb hA]

private theorem rawGain_eq_shape_integral {L : ℕ} {s b : ℝ≥0} (hsb : s ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (θ : UnitAddTorus (Fin 6))
    (hT : ∀ B : Finset Site, B.Nonempty →
      (flowG L b * chiReal L b * B.card) • contactOperator L b (fourierMark θ) B = rawGain L b θ B)
    (hbound : ∀ C : Set Site, C.Finite →
      ‖(flowG L b * chiReal L b) • contactOperator L b (fourierMark θ) C‖ ≤ chiReal L b) :
    (∑' B : Finset Site, (Auxiliary52.shapes L s b A {(B : Set Site)}).toReal • rawGain L b θ B) =
      (flowG L b * chiReal L b) • ∫ C, (Auxiliary52.mass C).toReal •
        contactOperator L b (fourierMark θ) C ∂Auxiliary52.shapes L s b A := by
  let H (C : Set Site) := (Auxiliary52.mass C).toReal •
    ((flowG L b * chiReal L b) • contactOperator L b (fourierMark θ) C)
  have hi : Integrable H (Auxiliary52.shapes L s b A) := integrable_weighted hsb hb hA _ _ hbound
  have he := shapes_expand (shapes_finite_ae hsb hb hA)
  rw [he] at hi
  have h := (hasSum_integral_measure hi).tsum_eq
  rw [← he] at h
  simp only [integral_smul_measure, integral_dirac (f := H)] at h
  rw [← integral_smul]
  have heq (C : Set Site) : (flowG L b * chiReal L b) •
      ((Auxiliary52.mass C).toReal • contactOperator L b (fourierMark θ) C) = H C :=
    smul_comm _ _ _
  simp_rw [heq, ← h]
  apply tsum_congr
  intro B
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [shapes_empty L s b hA]
  rw [← hT B hB]
  dsimp only [H]
  simp only [smul_smul, Auxiliary52.mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast]
  congr 1
  ring

private theorem compensated_derivative {x k a : ℝ} {d : ℝ → ℝ} {f : ℝ → ℂ} {v : ℂ}
    (hn : d x ≠ 0) (hd : HasDerivWithinAt d (a * d x) (Ioi x) x)
    (hf : HasDerivWithinAt f v (Ioi x) x) :
    HasDerivWithinAt (fun y => (k / d y) • f y) ((k / d x) • (v - a • f x)) (Ioi x) x := by
  have h := (hasDerivWithinAt_const x (Ioi x) k).fun_div hd hn
  refine (h.smul hf).congr_deriv ?_
  have he : (0 * d x - k * (a * d x)) / d x ^ 2 = -(k / d x * a) := by
    field_simp
    ring
  rw [he, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]

end Auxiliary2966

open Auxiliary2966

/-- eq:plane-wave-transport
The time integral uses the intensity coordinate and the Jacobian Gχ. -/
theorem future_fourier_mark_transport_of_inputs
    (h_future_volume_terminal_derivative : ∀ (L : ℕ) (_hL : 1 ≤ L) (βs βt : ℝ≥0) (_hst : βs ≤ βt)
        (_hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
        (chiReal L b / (chiReal L c * A.card)) •
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
      let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
      ∀ A : Finset Site, A.Nonempty →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
          (seedLaw βs βt) ∧
        HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
          (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
        let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b)
    (h_phi_time_derivative_rayleigh : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) (β : ℝ) ∧
      timeDeriv L (fun b : ℝ => phi L b.toNNReal θ) β =
        ((markRayleigh L β θ).re - 1) * phi L β θ)
    (h_future_volume_semigroup_mean : ∀ (L : ℕ) (_hL : 1 ≤ L) (βs βt : ℝ≥0) (_hst : βs ≤ βt)
        (_hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
          ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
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
          Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)))
    (h_phi_bounds : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      0 ≤ phi L β θ ∧ phi L β θ ≤ 1 ∧ 0 < Real.exp (-(β : ℝ)) / chiReal L β ∧
        Real.exp (-(β : ℝ)) / chiReal L β ≤ phi L β θ)
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := fun (b c : ℝ≥0) =>
    (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
    (chiReal L b / (chiReal L c * A.card)) •
      ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
  ∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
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
      ∫ b in (βs : ℝ)..(βt : ℝ), J b := by
  classical
  dsimp only
  intro θ A hA
  let p (x : ℝ) := phi L x.toNNReal θ
  let d (x : ℝ) := chiReal L x * p x
  let k := phi L βt θ * chiReal L βs / A.card
  let U (x : ℝ) := rawMark L βs x.toNNReal θ A
  let F (x : ℝ) := (k / d x) • U x
  let J (x : ℝ) :=
    (flowG L x * chiReal L x * (phi L βt θ / p x)) •
      Auxiliary52.cOp L βs x.toNNReal (markResidual L x.toNNReal θ) A
  let D (x : ℝ) := (seedSpatialMoment L βs x.toNNReal 0 A).toReal
  have hs (b : ℝ≥0) (hb : b ≤ βt) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβt
  have hs₀ : (βs : ℝ≥0∞) < criticalIntensity L := hs βs hst
  have hχ (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < chiReal L b :=
    chiReal_pos (by simpa using hb)
  have hp (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < phi L b θ :=
    (h_phi_bounds L hL b hb θ).2.2.1.trans_le (h_phi_bounds L hL b hb θ).2.2.2
  have hJac (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      flowG L b * chiReal L b ≠ 0 :=
    flow_nonzero hb (h_phi_time_derivative_rayleigh L hL b hb 0).2
  have hcomp (b c : ℝ≥0) (hb : βs ≤ b) (hbc : b ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L)
      (f : Set Site → ℝ≥0∞) (hf : Measurable f) :
      Auxiliary52.posOp L βs b (finLift (Auxiliary52.posOp L b c f)) A = Auxiliary52.posOp L βs c f A :=
    ((h_future_volume_semigroup_mean L hL βs c (hb.trans hbc) hc).2.1 f hf).2.1 b hb hbc A hA
  have hT (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) (B : Finset Site) (hB : B.Nonempty) :=
    contact_of_gain θ hB (hJac b hb) (integral_congr_ae (by
      filter_upwards [Auxiliary57.ae_exterior_clusters_finite hb B, exterior_rate_finite_ae L hL hb B] with ω hf hR
      have h := weighted_exterior_partition θ hf hR id (K := 1) (by simp)
      simp only [id_eq] at h
      rw [← h]
      refine tsum_congr fun C => ?_
      rw [← mass_smul_fourierMark θ C.1 (hf C)]
      simp only [Complex.real_smul]
      ac_rfl))
  have hTb (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :=
    scaled_contact_bound hL hb θ (hT b hb)
  have hRes (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) (C : Set Site) (hC : C.Finite) :
      ‖(flowG L b * chiReal L b) • markResidual L b θ C‖ ≤
        chiReal L b + chiReal L b / phi L b θ := by
    rw [markResidual, smul_sub, ← smul_mul_assoc]
    refine (norm_sub_le _ _).trans (add_le_add (hTb b hb C hC) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_fourierMark_le_one θ C hC)).trans
      (scaled_rayleigh_bound hb θ (hp b hb) (hTb b hb))
  have hDen (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      HasDerivWithinAt d (flowG L b * chiReal L b * (markRayleigh L b θ).re * d b) (Ici 0) b := by
    have hj := hJac b hb
    obtain ⟨hd, he⟩ := h_phi_time_derivative_rayleigh L hL b hb θ
    refine ((chi_derivative hj).fun_mul (fourier_factor_derivative hb θ hj hd he)).congr_deriv ?_
    simp only [d, p, Real.toNNReal_coe]
    ring
  have hdc : ContinuousOn d (Icc (βs : ℝ) βt) := by
    intro x hx
    have hx₀ := βs.coe_nonneg.trans hx.1
    simpa only [Real.coe_toNNReal _ hx₀] using
      (hDen x.toNNReal (hs _ (Real.toNNReal_le_iff_le_coe.mpr hx.2))).continuousWithinAt.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr βs.coe_nonneg))
  have hD : ContinuousOn D (Icc (βs : ℝ) βt) := by
    intro x hx
    have hx₀ : 0 ≤ x := βs.coe_nonneg.trans hx.1
    have hb := hs x.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hx.2)
    have hsb := (Real.le_toNNReal_iff_coe_le hx₀).mpr hx.1
    simpa only [Real.coe_toNNReal _ hx₀] using
      (h_future_volume_terminal_derivative L hL βs x.toNNReal hsb hb A hA).2.1.continuousWithinAt.mono
        Icc_subset_Ici_self
  clear h_future_volume_semigroup_mean h_future_volume_terminal_derivative
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  have hDle (x : ℝ) (hx : x ∈ Icc (βs : ℝ) βt) : D x ≤ |M| :=
    (le_abs_self _).trans ((hM x hx).trans (le_abs_self M))
  have hχle (b : ℝ≥0) (hb : b ≤ βt) : chiReal L b ≤ chiReal L βt := by
    rw [chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top hβt).ne (susceptibility_mono L hb)
  have hu : ContinuousOn U (Icc (βs : ℝ) βt) := by
    let C := chiReal L βt * (|M| * (chiReal L βt * A.card / chiReal L βs))
    have hC : 0 ≤ C := by positivity [hχ βs hs₀, hχ βt hβt]
    apply (show LipschitzOnWith C.toNNReal U (Icc (βs : ℝ) βt) from
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_).continuousOn
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm (U x), dist_comm x]
      exact this y hy x hx (le_of_not_ge hxy)
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    have hx₀ := βs.coe_nonneg.trans hx.1
    have hy₀ := βs.coe_nonneg.trans hy.1
    have hxb := (Real.le_toNNReal_iff_coe_le hx₀).mpr hx.1
    have hyb := Real.toNNReal_le_iff_le_coe.mpr hy.2
    have hxy' : x.toNNReal < y.toNNReal := (Real.toNNReal_lt_toNNReal_iff (hx₀.trans_lt hxy)).mpr hxy
    have h := rawMark_step_bound hL hxb hxy' hyb hβt hA θ (hDle x hx)
      (hcomp _ _ hxb hxy'.le (hs _ hyb))
    rw [dist_comm (U x), dist_comm x, dist_eq_norm, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy),
      Real.coe_toNNReal _ hC]
    simpa only [U, C, Real.coe_toNNReal _ hx₀, Real.coe_toNNReal _ hy₀] using h
  have hcont : ContinuousOn F (Icc (βs : ℝ) βt) := by
    refine (continuousOn_const.div hdc (fun x hx => ?_)).smul hu
    have hx₀ := βs.coe_nonneg.trans hx.1
    have hb := hs x.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hx.2)
    exact mul_ne_zero (by simpa only [Real.coe_toNNReal _ hx₀] using (hχ _ hb).ne') (hp _ hb).ne'
  have hder (b : ℝ≥0) (hsb : βs ≤ b) (hbt : b < βt) :
      HasDerivWithinAt F (J b) (Ioi (b : ℝ)) b := by
    have hb := hs b hbt.le
    have hj := hJac b hb
    let q := flowG L b * chiReal L b
    let r := (markRayleigh L b θ).re
    have hReal := rayleigh_real hb θ hj (hT b hb)
    have hRaw := rawMark_derivative hL hsb hbt hβt hA θ
      (fun c hbc hc => hcomp b c hsb hbc hc)
    rw [rawGain_eq_shape_integral hsb hb hA θ (hT b hb) (hTb b hb)] at hRaw
    have hd₀ : d b ≠ 0 := by
      simpa only [d, p, Real.toNNReal_coe] using (mul_ne_zero (hχ b hb).ne' (hp b hb).ne')
    refine (compensated_derivative (k := k) (f := U) hd₀
      ((hDen b hb).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr b.coe_nonneg))) hRaw).congr_deriv ?_
    have hW := integrable_weighted hsb hb hA (contactOperator L b (fourierMark θ)) _
      (fun C hC => unscale_bound hj (hTb b hb C hC))
    have hi := integrable_markedMass hsb hb hA θ
    have heq (C : Set Site) : (Auxiliary52.mass C).toReal • markResidual L b θ C =
        (Auxiliary52.mass C).toReal • contactOperator L b (fourierMark θ) C - r • markedMass θ C := by
      rw [markResidual, ← hReal, ← Complex.real_smul, smul_sub, smul_comm (Auxiliary52.mass C).toReal]
    have hK : k / d b = (phi L βt θ / phi L b θ) * (chiReal L βs / (chiReal L b * A.card)) := by
      simp only [k, d, p, Real.toNNReal_coe]
      field_simp [(hχ b hb).ne', (hp b hb).ne', show (A.card : ℝ) ≠ 0 by exact_mod_cast hA.card_ne_zero]
    simp only [J, U, p, Real.toNNReal_coe]
    rw [cOp_as_shape_integral hsb hb hA, hK]
    have heInt : (∫ C, (Auxiliary52.mass C).toReal • markResidual L b θ C ∂Auxiliary52.shapes L βs b A) =
        (∫ C, (Auxiliary52.mass C).toReal • contactOperator L b (fourierMark θ) C ∂Auxiliary52.shapes L βs b A) -
          r • rawMark L βs b θ A := by
      rw [integral_congr_ae (Eventually.of_forall heq)]
      simpa only [Pi.smul_apply, integral_smul] using integral_sub hW (hi.smul r)
    rw [heInt]
    simp only [smul_sub, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hright (x : ℝ) (hx : x ∈ Ioo (βs : ℝ) βt) : HasDerivWithinAt F (J x) (Ioi x) x := by
    have hx₀ := βs.coe_nonneg.trans hx.1.le
    simpa only [Real.coe_toNNReal _ hx₀] using hder x.toNNReal
      ((Real.le_toNNReal_iff_coe_le hx₀).mpr hx.1.le) (by exact_mod_cast (show (x.toNNReal : ℝ) < βt from by simpa only [Real.coe_toNNReal _ hx₀] using hx.2))
  let p₀ := Real.exp (-(βt : ℝ)) / chiReal L βt
  have hp₀ : 0 < p₀ := (h_phi_bounds L hL βt hβt θ).2.2.1
  have hpl (b : ℝ≥0) (hb : b ≤ βt) : p₀ ≤ phi L b θ := by
    refine le_trans ?_ (h_phi_bounds L hL b (hs b hb) θ).2.2.2
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hb))
      (hχ b (hs b hb)) (hχle b hb)
  have hJi : IntervalIntegrable J volume (βs : ℝ) βt := by
    refine intervalIntegrable_of_rightDerivative hst F J hright
      ((1 / p₀) * (|M| * (chiReal L βt + chiReal L βt / p₀))) (fun x hx => ?_)
    let b := x.toNNReal
    have hx₀ := βs.coe_nonneg.trans hx.1.le
    have hxb : (b : ℝ) = x := Real.coe_toNNReal _ hx₀
    have hb₁ := (Real.le_toNNReal_iff_coe_le hx₀).mpr hx.1.le
    have hb₂ := Real.toNNReal_le_iff_le_coe.mpr hx.2.le
    have hb := hs b hb₂
    let q := flowG L b * chiReal L b
    have hJ : J x = (phi L βt θ / phi L b θ) • Auxiliary52.cOp L βs b
        (fun C => q • markResidual L b θ C) A := by
      rw [Auxiliary52.cOp_row L _ _ hb hA, integral_smul, ← Auxiliary52.cOp_row L _ _ hb hA, smul_smul]
      simp only [J, p, q, b, hxb]
      rw [mul_comm]
    rw [hJ, norm_smul, Real.norm_of_nonneg (div_nonneg (hp βt hβt).le (hp b hb).le)]
    have ho := (bounded_seed_operator hb₁ hb hA _ _ (hRes b hb)).2
    have hD' : (seedSpatialMoment L βs b 0 A).toReal ≤ |M| := hDle x (Ioo_subset_Icc_self hx)
    have hr := div_le_div₀ zero_le_one (h_phi_bounds L hL βt hβt θ).2.1 hp₀ (hpl b hb₂)
    have hxχ := hχle b hb₂
    have hv := add_le_add hxχ (div_le_div₀ (hχ βt hβt).le hxχ hp₀ (hpl b hb₂))
    exact (mul_le_mul_of_nonneg_left ho (div_nonneg (hp βt hβt).le (hp b hb).le)).trans
      (mul_le_mul hr (mul_le_mul hD' hv (by positivity [hχ b hb, hp b hb]) (abs_nonneg _))
        (by positivity [hχ b hb, hp b hb]) (by positivity))
  have hStart : F βs = (phi L βt θ / phi L βs θ) • fourierMark θ A := by
    have hDiag : rawMark L βs βs θ A = markedMass θ A := by
      apply sub_eq_zero.mp
      simpa [hitWeight] using rawMark_exterior hL le_rfl hs₀ hA θ
    simp only [F, k, d, U, p, Real.toNNReal_coe, hDiag, markedMass, Auxiliary52.mass,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast, smul_smul]
    congr 1
    field_simp [(hχ βs hs₀).ne', (hp βs hs₀).ne', show (A.card : ℝ) ≠ 0 by exact_mod_cast hA.card_ne_zero]
  have hEnd : F βt = Auxiliary52.cOp L βs βt (fourierMark θ) A := by
    rw [cOp_as_shape_integral hst hβt hA]
    simp only [F, k, d, U, p, Real.toNNReal_coe, rawMark, markedMass]
    congr 1
    field_simp [(hχ βt hβt).ne', (hp βt hβt).ne', show (A.card : ℝ) ≠ 0 by exact_mod_cast hA.card_ne_zero]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcont hright hJi
  change (∫ x in (βs : ℝ)..(βt : ℝ), J x) = F βt - F βs at hFTC
  rw [hEnd, hStart] at hFTC
  refine ⟨Auxiliary52.integrable_seed hst hβt hA (bounded_seed_operator hst hβt hA _ 1
    (norm_fourierMark_le_one θ)).1, ?_, hJi, ?_⟩
  · intro b hsb hbt
    have hb := hs b hbt
    exact Auxiliary52.integrable_seed hsb hb hA (bounded_seed_operator hsb hb hA _ _
      (fun C hC => unscale_bound (hJac b hb) (hRes b hb C hC))).1
  · exact (eq_sub_iff_add_eq.mp hFTC).symm.trans (add_comm _ _)

end Z6
