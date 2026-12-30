module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.FutureVolumeSemigroupMeanAux
import all Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.StoppedReciprocalCoupling
import all Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Defs.Sec5
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Calculus pieces for the transported admissible mark energy estimate

The integrability of the boundary forcing term, the derivative of `N = energy / χ` in the
intensity, and the integration of the linear differential inequality `N' + N/2 ≤ K ε` in the time
`t = log χ`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2342

open Auxiliary77 (Site Shape)
open Set

private theorem restricted_tsum (f : Set Site → ℝ≥0∞) (hf : ∀ A, ¬ A.Finite → f A = 0) :
    (∑' A, f A) = ∑' A : Finset Site, f A := by
  classical
  calc
    _ = ∑' A : {A : Set Site // A.Finite}, f A.1 :=
      (tsum_congr fun A => by
        by_cases hA : A.Finite <;> simp [hA, hf]).trans
          (tsum_subtype {A : Set Site | A.Finite} f).symm
    _ = _ := (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun A => f A.1)).symm

private theorem exterior_atom_zero {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (C : Finset Site) (A : Set Site)
    (hA : ¬ A.Finite) : percolationMeasure L β {ω | A ∈ clustersOff C ω} = 0 := by
  have hh : ∀ᵐ ω ∂percolationMeasure L β, A ∉ clustersOff C ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    rintro ⟨x, _, rfl⟩
    exact hA ((hw x).subset fun _ hx => Auxiliary13.mem_cluster_of_closeAt hx)
  simpa only [not_not] using ae_iff.mp hh

private theorem exterior_atoms {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (C : Finset Site) :
    (∑' A : Set Site, percolationMeasure L β {ω | A ∈ clustersOff C ω} *
      ((A.encard : ℝ≥0∞) * mergeRate L C A)) = attachMoment L β C 1 := by
  classical
  rw [restricted_tsum _ (fun A hA => by rw [exterior_atom_zero hb C A hA, zero_mul])]
  change (∑' A : Finset Site, Auxiliary93.shapeProb L β C A *
    (((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A)) = _
  rw [← Auxiliary93.shape_lintegral L β C (fun A => ((A : Set Site).encard : ℝ≥0∞) *
    mergeRate L C A), ← Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  let F (A : Set Site) := if A.Finite then (A.encard : ℝ≥0∞) * mergeRate L C A else 0
  have hfin (A : clustersOff C ω) : (A.1 : Set Site).Finite := by
    obtain ⟨x, _, hx⟩ := A.2
    rw [hx]
    exact (hω x).subset fun _ hy => Auxiliary13.mem_cluster_of_closeAt hy
  have heq := Auxiliary45.tsum_clustersOff_eq_finset C ω F (fun A hA => ite_eq_right hA)
  simpa only [Set.indicator_apply, F, Finset.finite_toSet, ite_true, hfin] using heq.symm

theorem boundary_le {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    boundaryMass L b ≤ ENNReal.ofReal ((flowG L b ^ 2)⁻¹) := by
  let χ := susceptibility L b
  let d := ENNReal.ofReal (flowG L b ^ 2 * chiReal L b ^ 3)
  let p (C : Finset Site) := percolationMeasure L b {ω | cluster ω 0 = (C : Set Site)}
  let w (C : Finset Site) (A : Set Site) := percolationMeasure L b {ω | A ∈ clustersOff C ω} *
    ((A.encard : ℝ≥0∞) * mergeRate L C A)
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hb)
  unfold boundaryMass
  rw [Auxiliary257.lintegral_boundaryMeasure]
  refine (tsum_le_tsum (fun q => mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
    (by linarith [Real.exp_pos (-((b : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))])))).trans ?_
  change (∑' q : Finset Site × Set Site × Set Site,
    p q.1 / (q.1.card : ℝ≥0∞) * w q.1 q.2.1 * w q.1 q.2.2 / d) ≤ _
  rw [tsum_prod (f := fun (C : Finset Site) (q : Set Site × Set Site) =>
    p C / (C.card : ℝ≥0∞) * w C q.1 * w C q.2 / d)]
  have hs (C : Finset Site) :
      (∑' q : Set Site × Set Site, p C / (C.card : ℝ≥0∞) * w C q.1 * w C q.2 / d) =
        p C / (C.card : ℝ≥0∞) * (attachMoment L b C 1)^2 / d := by
    rw [tsum_prod (f := fun (A D : Set Site) => p C / (C.card : ℝ≥0∞) * w C A * w C D / d)]
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    rw [show (∑' A, w C A) = attachMoment L b C 1 from exterior_atoms hb C]
    ring
  simp_rw [hs]
  have hp : (∑' C, p C * (C.card : ℝ≥0∞)) = χ := by
    simpa only [χ, p, susceptibility, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      using (lintegral_comp_cluster_eq_tsum hb fun C => (C.encard : ℝ≥0∞)).symm
  calc
    _ ≤ ∑' C, (p C * (C.card : ℝ≥0∞)) * χ^2 / d := by
      apply tsum_le_tsum
      intro C
      refine (ENNReal.div_le_div_right
        (mul_le_mul_right (pow_le_pow_left' (Auxiliary49.attachMoment_one_le hL b C) 2) _) _).trans_eq ?_
      by_cases hC : C.card = 0
      · simp [hC]
      · have hc : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC
        have he : p C / (C.card : ℝ≥0∞) * ((C.card : ℝ≥0∞) * χ)^2 =
            p C * ((C.card : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹) * C.card * χ^2 := by
          simp only [div_eq_mul_inv]
          ring
        rw [he, ENNReal.mul_inv_cancel hc (by simp), mul_one]
    _ = ENNReal.ofReal ((flowG L b ^ 2)⁻¹) := by
      simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right, hp, ← div_eq_mul_inv]
      have hχE : ENNReal.ofReal (chiReal L b) = χ := by
        rw [chiReal_coe]
        exact ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne
      rw [show χ * χ ^ 2 = χ ^ 3 by ring, ← hχE, ← ENNReal.ofReal_pow hχ.le,
        show d = ENNReal.ofReal (flowG L b ^ 2 * chiReal L b ^ 3) from rfl,
        ← ENNReal.ofReal_div_of_pos (by positivity : 0 < flowG L b ^ 2 * chiReal L b ^ 3)]
      congr 1
      field_simp

-- The joint threshold coupling gives measurable probabilities as the intensity varies.
private theorem measurable_probability (L : ℕ) {E : Set (Bond → Bool)} (hE : MeasurableSet E) :
    Measurable fun b : ℝ≥0 => percolationMeasure L b E := by
  open PercLib.Percolation.Bond in
  let q := intensityProfile (Bridge.boxKernel L)
  let cfg := fun (p : ℝ≥0 × (Sym2 Site → unitInterval)) =>
    Bridge.toBondConfig {e | p.2 e ≤ q p.1 e}
  have hm : Measurable cfg := by
    apply Bridge.measurable_toBondConfig.comp
    apply measurable_set_iff.mpr
    intro e
    apply measurableSet_setOfPred.mp
    exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply e).comp measurable_snd))
      ((PercLib.Percolation.Bond.continuous_intensityProfile (Bridge.boxKernel L) e).measurable.comp
        measurable_fst)
  let μ := Measure.infinitePi fun _ : Sym2 Site => (volume : Measure unitInterval)
  have hμ (b : ℝ≥0) : percolationMeasure L b = μ.map (fun u => cfg (b, u)) := by
    rw [Bridge.percolationMeasure_eq_map]
    change (PercLib.Probability.prodBernoulli (q b)).map _ = _
    rw [← PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli,
      Measure.map_map Bridge.measurable_toBondConfig]
    · rfl
    · exact measurable_set_iff.mpr fun e => ((measurable_pi_apply e) measurableSet_Iic).mem
  have hI : Measurable (E.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hE
  have hsec := (hI.comp hm).lintegral_prod_right' (ν := μ)
  convert hsec using 1
  funext b
  rw [hμ, ← lintegral_indicator_one hE]
  exact lintegral_map hI (show Measurable (fun u => cfg (b, u)) from hm.comp measurable_prodMk_left)

private theorem boundary_eq_finite {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    boundaryMass L β =
      ∑' C : Finset Site, ∑' A : Finset Site, ∑' D : Finset Site,
        Auxiliary257.cM L β (C, A, D) * overlapFactor L β (C, A, D) := by
  rw [boundaryMass, Auxiliary257.lintegral_boundaryMeasure]
  change (∑' q : Finset Site × Set Site × Set Site,
    Auxiliary257.cM L β q * overlapFactor L β q) = _
  rw [tsum_prod (f := fun (C : Finset Site) (q : Set Site × Set Site) =>
    Auxiliary257.cM L β (C, q.1, q.2) * overlapFactor L β (C, q.1, q.2))]
  apply tsum_congr
  intro C
  rw [tsum_prod (f := fun (A D : Set Site) => Auxiliary257.cM L β (C, A, D) *
    overlapFactor L β (C, A, D)), restricted_tsum]
  · apply tsum_congr
    intro A
    exact restricted_tsum _ fun D hD => by
      simp [Auxiliary257.cM, exterior_atom_zero hb C D hD]
  · intro A hA
    simp [Auxiliary257.cM, exterior_atom_zero hb C A hA]

private theorem measurable_chi (L : ℕ) : Measurable (chiReal L) :=
  ((show Monotone (susceptibility L) from fun _ _ h => susceptibility_mono L h).measurable.ennreal_toReal).comp
    measurable_real_toNNReal

private theorem measurable_growth (L : ℕ) : Measurable (flowG L) := by
  have he : (fun b => derivWithin (chiReal L) (Ici 0) b) = fun b =>
    if b = 0 then derivWithin (chiReal L) (Ici 0) 0 else if 0 < b then deriv (chiReal L) b else 0 := by
    funext b
    split_ifs with h hp
    · subst b; rfl
    · exact derivWithin_of_mem_nhds (Ici_mem_nhds hp)
    · exact derivWithin_zero_of_notMem_closure (by simpa using lt_of_le_of_ne (le_of_not_gt hp) h)
  exact (he.symm ▸ Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Ioi (measurable_deriv _) measurable_const)).div
      ((measurable_chi L).pow_const 2)

theorem boundary_integrable {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L)
    (hst : s ≤ t) (hs : 0 < s) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    IntervalIntegrable (fun b : ℝ => Real.exp (-(flowTime L t - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b) volume (s : ℝ) t := by
  let I := Set.Icc (s : ℝ) (t : ℝ)
  have hst' : (s : ℝ) ≤ t := hst
  have hx0 (x : ℝ) (hx : x ∈ I) : 0 < x := (show 0 < (s : ℝ) from hs).trans_le hx.1
  have hsub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa only [ENNReal.ofReal_coe_nnreal] using ht)
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < flowG L x := by
    have hh := Auxiliary243.flowG_pos hL (β := x.toNNReal) (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hsub x hx)
    rwa [Real.coe_toNNReal _ (hx0 x hx).le] at hh
  have hcontχ : ContinuousOn (chiReal L) I := fun x hx =>
    (Auxiliary269.analyticOnNhd_chiReal L x ⟨hx0 x hx, hsub x hx⟩).continuousAt.continuousWithinAt
  have hcontG : ContinuousOn (flowG L) I := by
    intro x hx
    have h := (((Auxiliary269.analyticOnNhd_chiReal L).deriv x ⟨hx0 x hx, hsub x hx⟩).continuousAt.div
      ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hx0 x hx, hsub x hx⟩).continuousAt.pow 2)
      (pow_ne_zero _ (chiReal_pos (hsub x hx)).ne')).continuousWithinAt (s := I)
    apply h.congr
    · intro y hy
      rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds (hx0 y hy))]
      rfl
    · rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds (hx0 x hx))]
      rfl
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst') hcontG
  obtain ⟨Gmax, hmax⟩ := (isCompact_Icc.image_of_continuousOn hcontG).bddAbove
  have hχmono (x : ℝ) (hx : x ∈ I) : chiReal L x ≤ chiReal L t := by
    unfold chiReal
    exact ENNReal.toReal_mono (susceptibility_lt_top (by simpa using ht)).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hx.2))
  let F (x : ℝ) : ℝ≥0∞ := ∑' C : Finset Site, ∑' A : Finset Site, ∑' D : Finset Site,
    Auxiliary257.cM L x.toNNReal (C, A, D) * overlapFactor L x.toNNReal (C, A, D)
  have hF : Measurable F := by
    refine Measurable.tsum fun C => Measurable.tsum fun A => Measurable.tsum fun D => ?_
    have hr := (measurable_probability L (measurableSet_cluster_eq 0 (C : Set Site))).comp measurable_real_toNNReal
    have hA := (measurable_probability L (Auxiliary45.measurableSet_mem_clustersOff C (A : Set Site))).comp measurable_real_toNNReal
    have hD := (measurable_probability L (Auxiliary45.measurableSet_mem_clustersOff C (D : Set Site))).comp measurable_real_toNNReal
    unfold Auxiliary257.cM overlapFactor
    have hc : Measurable fun x : ℝ => chiReal L (x.toNNReal : ℝ) :=
      (measurable_chi L).comp (NNReal.continuous_coe.measurable.comp measurable_real_toNNReal)
    have hg : Measurable fun x : ℝ => flowG L (x.toNNReal : ℝ) :=
      (measurable_growth L).comp (NNReal.continuous_coe.measurable.comp measurable_real_toNNReal)
    fun_prop
  have hM : AEMeasurable (fun x : ℝ => (boundaryMass L x.toNNReal).toReal) (volume.restrict I) := by
    apply hF.ennreal_toReal.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact congrArg ENNReal.toReal
      (boundary_eq_finite (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hsub x hx)).symm
  have hclock : Measurable (flowTime L) := (measurable_chi L).log
  have hj := ((((measurable_const (a := flowTime L t)).sub hclock).neg.div_const (2 : ℝ)).exp.aemeasurable.mul hM).mul
    (measurable_growth L).aemeasurable |>.mul (measurable_chi L).aemeasurable
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst']
  refine IntegrableOn.of_bound (measure_Icc_lt_top) hj.aestronglyMeasurable
    ((flowG L x₀ ^ 2)⁻¹ * Gmax * chiReal L t) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  have hg := hpos x hx
  have hg₀ := hpos x₀ hx₀
  have hbE := boundary_le (b := x.toNNReal) hL (hsub x hx)
  rw [Real.coe_toNNReal _ (hx0 x hx).le] at hbE
  have hb := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ (flowG L x ^ 2)⁻¹) hbE
  have hb' := hb.trans (inv_anti₀ (sq_pos_of_pos hg₀)
    (pow_le_pow_left₀ hg₀.le (hmin hx) 2))
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    ENNReal.toReal_nonneg) hg.le) (chiReal_pos (hsub x hx)).le)]
  have htime := Auxiliary269.flowTime_mono_real (hx0 x hx).le hx.2
    (show ENNReal.ofReal (t : ℝ) < criticalIntensity L by simpa only [ENNReal.ofReal_coe_nnreal] using ht)
  have he : Real.exp (-(flowTime L t - flowTime L x) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ 1 * (flowG L x₀ ^ 2)⁻¹ * Gmax * chiReal L t := by
      have hm := hmax ⟨x, hx, rfl⟩
      have hm0 := hg.le.trans hm
      gcongr
      all_goals first | exact hχmono x hx | exact (chiReal_pos (hsub x hx)).le
    _ = _ := by rw [one_mul]

theorem window_left_pos {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) {K K' : ℕ → ℝ} {T : ℝ}
    (history : EntryHistory L δ M c₀ K K' T)
    {s e t : ℝ≥0} (he : (e : ℝ≥0∞) < criticalIntensity L)
    (hentry : flowTime L e = entryS0 L) (hehalf : (1 / 2 : ℝ) ≤ e)
    (het : e ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hstart : entryS0 L ≤ flowTime L t)
    (hrec : (flowLambda L t)⁻¹ ≤ (flowLambda L e)⁻¹ +
      (21 / 2 + δ) * (flowTime L t - entryS0 L))
    (hlog : max 11 (-Real.log c₀) ≤ Real.log (rangeCount L))
    (hwin : flowTime L t - flowTime L s ≤ Real.log (1 / flowLambda L t) / 2) :
    0 < s := by
  let B : ℝ := (rangeCount L : ℝ) / c₀
  let n : ℝ := Real.log (rangeCount L)
  let Δ := flowTime L t - entryS0 L
  have hn : 11 ≤ n := (le_max_left _ _).trans hlog
  have hnl : -Real.log c₀ ≤ n := (le_max_right _ _).trans hlog
  have hD : (0 : ℝ) < rangeCount L := Nat.cast_pos.mpr (rangeCount_pos hL)
  have hB : 0 < B := div_pos hD hc₀
  have hss : entryS0 L = (1 + n)^2 := entryS0_eq L
  have hs₀ : 1 ≤ entryS0 L / 2 := by rw [hss]; nlinarith
  have hB11 : 11 ≤ B := by
    have h := Real.add_one_le_exp n
    rw [show Real.exp n = (rangeCount L : ℝ) from Real.exp_log hD] at h
    exact (by linarith : (11 : ℝ) ≤ rangeCount L).trans (le_div_self hD.le hc₀ hc₀₁)
  have hlogB : Real.log B ≤ entryS0 L := by
    dsimp only [B]
    rw [Real.log_div hD.ne' hc₀.ne', hss]
    change n - Real.log c₀ ≤ (1 + n)^2
    nlinarith
  have hlambda : 0 < flowLambda L t :=
    flowLambda_pos hL (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (hehalf.trans het))
      (by simpa only [ENNReal.ofReal_coe_nnreal] using ht)
  have he₀ := (history.2 e he (by linarith [hentry]) hentry.le).2.1
  have heinv : (flowLambda L e)⁻¹ ≤ B := by
    have hE : 0 < c₀ * entryJ L := mul_pos hc₀ (entryJ_pos hL)
    refine (inv_anti₀ hE he₀).trans_eq ?_
    dsimp only [B]
    rw [entryJ]
    field_simp
  have hq : 1 / flowLambda L t ≤ B + 11 * Δ := by
    rw [one_div]
    exact hrec.trans (add_le_add heinv (mul_le_mul_of_nonneg_right
      (by linarith [history.1.2.1]) (sub_nonneg.mpr hstart)))
  have hfact : 0 < 1 + 11 * Δ / B := by
    have : 0 ≤ Δ := sub_nonneg.mpr hstart
    positivity
  have hqlog := Real.log_le_log (one_div_pos.mpr hlambda) hq
  rw [show B + 11 * Δ = B * (1 + 11 * Δ / B) by field_simp,
    Real.log_mul hB.ne' hfact.ne'] at hqlog
  have hfrac : 11 * Δ / B ≤ Δ :=
    (div_le_iff₀ hB).mpr (by nlinarith [mul_le_mul_of_nonneg_right hB11 (sub_nonneg.mpr hstart)])
  have hsTime : 1 ≤ flowTime L s := by
    have hh := Real.log_le_sub_one_of_pos hfact
    dsimp [Δ] at hqlog hfrac hh
    linarith
  by_contra! hz
  have hle : (s : ℝ) ≤ 1 / 2 := by exact le_trans (show (s : ℝ) ≤ 0 from hz) (by norm_num)
  have hcrit : ENNReal.ofReal (1 / 2 : ℝ) < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hehalf).trans_lt (by simpa only [ENNReal.ofReal_coe_nnreal] using he)
  have hmon := Auxiliary269.flowTime_mono_real s.coe_nonneg hle hcrit
  linarith [Auxiliary269.flowTime_half_lt hL]

/-- The intensity derivative of `χ` is `G χ²` (positive subcritical intensity). -/
theorem chi_hasDerivAt {L : ℕ} {x : ℝ} (hx0 : 0 < x)
    (hx : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (chiReal L) (flowG L x * chiReal L x ^ 2) x := by
  have hχ : 0 < chiReal L x := chiReal_pos hx
  have hd := ((Auxiliary269.analyticOnNhd_chiReal L) x ⟨hx0, hx⟩).differentiableAt.hasDerivAt
  convert hd using 1
  rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
  field_simp

/-- The time `t = log χ` has intensity derivative `G χ`. -/
theorem flowTime_hasDerivAt {L : ℕ} {x : ℝ} (hx0 : 0 < x)
    (hx : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
  have hχ : 0 < chiReal L x := chiReal_pos hx
  have h := (chi_hasDerivAt hx0 hx).log hχ.ne'
  rw [show flowG L x * chiReal L x = flowG L x * chiReal L x ^ 2 / chiReal L x by
    field_simp]
  exact h

/-- The derivative of `N = E / χ`, written in the form `D · G · χ`. -/
theorem div_chi_hasDerivWithinAt {L : ℕ} {x : ℝ} (hL : 1 ≤ L) (hx0 : 0 < x)
    (hx : ENNReal.ofReal x < criticalIntensity L) {s : Set ℝ} {E : ℝ → ℝ} {E' : ℝ}
    (hE : HasDerivWithinAt E E' s x) :
    HasDerivWithinAt (fun y => E y / chiReal L y)
      ((E' / (flowG L x * chiReal L x ^ 2) - E x / chiReal L x) * flowG L x * chiReal L x) s x := by
  have hχ : 0 < chiReal L x := chiReal_pos hx
  have hG : 0 < flowG L x := by
    have h := Auxiliary243.flowG_pos hL (β := x.toNNReal) hx
    rwa [Real.coe_toNNReal _ hx0.le] at h
  have h := hE.div (chi_hasDerivAt hx0 hx).hasDerivWithinAt hχ.ne'
  convert h using 1
  field_simp

/-- Integration of the linear differential inequality `N' ≤ (K ε - N/2) t'` (all derivatives
one-sided within `[a, ∞)`), with integrating factor `e^(t/2)`. -/
theorem ode_integrate {a b K : ℝ} (hab : a ≤ b) {N t g ε Dv : ℝ → ℝ}
    (hN : ∀ x ∈ Icc a b, HasDerivWithinAt N (Dv x * g x) (Ici a) x)
    (ht : ∀ x ∈ Icc a b, HasDerivWithinAt t (g x) (Ici a) x)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hD : ∀ x ∈ Icc a b, Dv x + N x / 2 ≤ K * ε x)
    (hJ : IntervalIntegrable (fun x => Real.exp (-(t b - t x) / 2) * ε x * g x) volume a b) :
    N b ≤ Real.exp (-(t b - t a) / 2) * N a +
      K * ∫ x in a..b, Real.exp (-(t b - t x) / 2) * ε x * g x := by
  let M : ℝ → ℝ := fun x => Real.exp (t x / 2) * N x
  have hM : ∀ x ∈ Icc a b, HasDerivWithinAt M
      (Real.exp (t x / 2) * (g x / 2) * N x + Real.exp (t x / 2) * (Dv x * g x)) (Ici a) x := by
    intro x hx
    exact ((ht x hx).div_const 2).exp.mul (hN x hx)
  have hcont : ContinuousOn M (Icc a b) := fun x hx =>
    (hM x hx).continuousWithinAt.mono Icc_subset_Ici_self
  let φ : ℝ → ℝ := fun x => K * Real.exp (t b / 2) * (Real.exp (-(t b - t x) / 2) * ε x * g x)
  have hφ : IntegrableOn φ (Icc a b) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hJ).const_mul _
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hcont
    (fun x hx => (hM x (Ioo_subset_Icc_self hx)).mono (Ioi_subset_Ici hx.1.le)) hφ
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      have he : Real.exp (t b / 2) * Real.exp (-(t b - t x) / 2) = Real.exp (t x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpos := Real.exp_pos (t x / 2)
      have hle := mul_le_mul_of_nonneg_left (hD x hx') (mul_nonneg hpos.le (hg x hx'))
      calc _ = Real.exp (t x / 2) * g x * (Dv x + N x / 2) := by ring
        _ ≤ Real.exp (t x / 2) * g x * (K * ε x) := hle
        _ = φ x := by simp only [φ]; rw [← he]; ring)
  have hint : (∫ y in a..b, φ y) = K * Real.exp (t b / 2) *
      ∫ x in a..b, Real.exp (-(t b - t x) / 2) * ε x * g x :=
    intervalIntegral.integral_const_mul _ _
  rw [hint] at key
  simp only [M] at key
  set I := ∫ x in a..b, Real.exp (-(t b - t x) / 2) * ε x * g x
  have hE : 0 < Real.exp (t b / 2) := Real.exp_pos _
  have he2 : Real.exp (-(t b - t a) / 2) * Real.exp (t b / 2) = Real.exp (t a / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : (N b - Real.exp (-(t b - t a) / 2) * N a - K * I) * Real.exp (t b / 2) ≤ 0 := by
    have : (N b - Real.exp (-(t b - t a) / 2) * N a - K * I) * Real.exp (t b / 2) =
        Real.exp (t b / 2) * N b - Real.exp (t a / 2) * N a -
          K * Real.exp (t b / 2) * I := by rw [← he2]; ring
    rw [this]; linarith
  have h4 := nonpos_of_mul_nonpos_left h3 hE
  linarith

/-- Cauchy-Schwarz for a weighted row: `|∑ w K v|² ≤ (∑ w |K|²)(∑ w |v|²)`. -/
theorem row_sq_le {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w : ι → ℝ) (hw : ∀ A, 0 ≤ w A) (K v : ι → ℂ) :
    ‖∑' C, (w C : ℂ) * K C * v C‖ₑ ^ 2 ≤
      (∑' C, ENNReal.ofReal (w C) * ‖K C‖ₑ ^ 2) * ∑' C, ENNReal.ofReal (w C) * ‖v C‖ₑ ^ 2 := by
  have half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  let r (C : ι) := ENNReal.ofReal (w C) ^ (1 / 2 : ℝ)
  have hr (C : ι) : r C ^ 2 = ENNReal.ofReal (w C) := half_sq _
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    Real.HolderConjugate.two_two
    (measurable_of_countable (fun C => r C * ‖K C‖ₑ)).aemeasurable
    (measurable_of_countable (fun C => r C * ‖v C‖ₑ)).aemeasurable
  simp only [lintegral_count, ENNReal.rpow_two, mul_pow, hr] at hcs
  have hval : ‖∑' C, (w C : ℂ) * K C * v C‖ₑ ≤
      (∑' C, ENNReal.ofReal (w C) * ‖K C‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (∑' C, ENNReal.ofReal (w C) * ‖v C‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    refine eNorm_tsum_le_tsum_eNorm.trans ?_
    have hwc (C : ι) : ‖(w C : ℂ)‖ₑ = ENNReal.ofReal (w C) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hw C)]
    simp only [eNorm_mul, hwc]
    have hf (C : ι) : (r C * ‖K C‖ₑ) * (r C * ‖v C‖ₑ) =
        ENNReal.ofReal (w C) * ‖K C‖ₑ * ‖v C‖ₑ := by
      rw [← hr C]
      ring
    simpa only [Pi.mul_apply, hf] using hcs
  simpa only [mul_pow, half_sq] using pow_le_pow_left' hval 2

/-- The anchored row bound: a weighted row with `∑ w |K|² ≤ B²` against a unit vector is at most `B`. -/
theorem row_bound {ι : Type*} [Countable ι] (w : ι → ℝ) (hw : ∀ A, 0 ≤ w A) (K v : ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hK : (∑' C, ENNReal.ofReal (w C) * ‖K C‖ₑ ^ 2) ≤ ENNReal.ofReal (B ^ 2))
    (hv : (∑' C, ENNReal.ofReal (w C) * ‖v C‖ₑ ^ 2) = 1) :
    ‖∑' C, (w C : ℂ) * K C * v C‖ ≤ B := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h := ((row_sq_le w hw K v).trans_eq (by rw [hv, mul_one])).trans hK
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h
  have h2 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).mp h2

end Auxiliary2342
end Z6
