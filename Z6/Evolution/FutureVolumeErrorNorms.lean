module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import PercLib.Percolation.Bond.IntensityScaling
import PercLib.Probability.Coupling.Monotone

/-! # Future volume error norms -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary54

private abbrev Site := Fin 6 → ℤ

private theorem lift_meas {E : Type*} [Zero E] [MeasurableSpace E] (f : Finset Site → E) :
    Measurable (finLift f) := by
  apply (measurable_const (a := (0 : E))).measurable_of_countable_ne
  apply Set.Countable.ofPred_finite.mono
  intro s hs
  by_contra h
  exact hs (by simp [finLift, show ¬ s.Finite from h])

private theorem meas_expect (L : ℕ) (F : ℝ≥0 → (Bond → Bool) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun b => ∫⁻ ω, F b ω ∂percolationMeasure L b := by
  open PercLib.Percolation.Bond in
  let q := intensityProfile (Bridge.boxKernel L)
  let cfg := fun (p : ℝ≥0 × (Sym2 Site → unitInterval)) =>
    Bridge.toBondConfig {e | p.2 e ≤ q p.1 e}
  have hm : Measurable cfg := by
    apply Bridge.measurable_toBondConfig.comp
    apply measurable_set_iff.mpr
    intro e
    apply measurableSet_setOfPred.mp
    change MeasurableSet {p : ℝ≥0 × (Sym2 Site → unitInterval) | (p.2 e : ℝ) ≤ (q p.1 e : ℝ)}
    exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply e).comp measurable_snd))
      ((PercLib.Percolation.Bond.continuous_intensityProfile (Bridge.boxKernel L) e).measurable.comp
        measurable_fst)
  let ν := Measure.infinitePi fun _ : Sym2 Site => (volume : Measure unitInterval)
  have hμ (b : ℝ≥0) : percolationMeasure L b = ν.map (fun u => cfg (b, u)) := by
    rw [Bridge.percolationMeasure_eq_map]
    change (PercLib.Probability.prodBernoulli (q b)).map _ = _
    rw [← PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli,
      Measure.map_map Bridge.measurable_toBondConfig]
    · rfl
    · exact measurable_set_iff.mpr fun e => ((measurable_pi_apply e) measurableSet_Iic).mem
  convert (hF.comp (measurable_fst.prodMk hm)).lintegral_prod_right' (ν := ν) using 1
  funext b
  rw [hμ, lintegral_map (show Measurable (F b) from hF.comp measurable_prodMk_left)
    (show Measurable (fun u => cfg (b, u)) from hm.comp measurable_prodMk_left)]
  rfl

private theorem meas_chi (L : ℕ) : Measurable (chiReal L) :=
  ((show Monotone (susceptibility L) from fun _ _ h => susceptibility_mono L h).measurable
    |>.ennreal_toReal).comp measurable_real_toNNReal

private theorem meas_G (L : ℕ) : Measurable (flowG L) := by
  have hd : Measurable fun b => derivWithin (chiReal L) (Ici 0) b := by
    classical
    have heq : (fun b => derivWithin (chiReal L) (Ici 0) b) =
        fun b => if b = 0 then derivWithin (chiReal L) (Ici 0) 0 else
          if 0 < b then deriv (chiReal L) b else 0 := by
      funext b
      split_ifs with h hp
      · subst b
        rfl
      · exact derivWithin_of_mem_nhds (Ici_mem_nhds hp)
      · exact derivWithin_zero_of_notMem_closure (by simpa using lt_of_le_of_ne (le_of_not_gt hp) h)
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite measurableSet_Ioi (measurable_deriv _) measurable_const)
  exact hd.div ((meas_chi L).pow_const 2)

private theorem meas_rate (L : ℕ) (A : Finset Site) :
    Measurable fun b : ℝ≥0 => attachRate L b 1 A := by
  have hm (x : {x : Site // x ∉ A}) : Measurable fun b => offMoment L b A 1 x := by
    simp only [offMoment, pow_one, clusterOff_of_notMem x.property]
    exact meas_expect _ _ ((Bridge.measurable_coe_encard.comp (measurable_clusterOff A x)).comp
      measurable_snd)
  simp only [attachRate, attachMoment, volumeMoment_one, ← chiReal_coe]
  exact ((Measurable.tsum fun x => measurable_const.mul (hm x)).ennreal_toReal).div
    ((((meas_G L).comp NNReal.continuous_coe.measurable).mul measurable_const).mul
      ((meas_chi L).comp NNReal.continuous_coe.measurable))

private theorem off_le (L : ℕ) (b : ℝ≥0) (A : Finset Site) (x : Site) (hx : x ∉ A) :
    offMoment L b A 1 x ≤ susceptibility L b := by
  simp only [offMoment, pow_one, clusterOff_of_notMem hx]
  calc _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L b := by
         apply lintegral_mono
         intro ω
         apply ENat.toENNReal_le.mpr
         apply encard_le_encard
         intro y hy
         apply (isUpperSet_connection x y) (a := closeAt A ω) (b := ω) _ hy
         intro e
         classical
         simp only [closeAt]
         split_ifs <;> simp
       _ = _ := by
         have h := lintegral_cluster_add L b 0 x (fun s => (s.encard : ℝ≥0∞))
         simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using h

private theorem attach_le {L : ℕ} (hL : 1 ≤ L) (b : ℝ≥0) (A : Finset Site) :
    attachMoment L b A 1 ≤ A.card * susceptibility L b := by
  have hrow (a : Site) : ∑' x : Site, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc _ = ∑' x : Site, ENNReal.ofReal (interaction L x) := (Equiv.subRight a).tsum_eq _
         _ = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
            (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
            PercLib.Analysis.tsum_boxStep (by decide) hL]
          simp
  calc _ ≤ ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) * susceptibility L b :=
         tsum_le_tsum fun x => mul_le_mul_right (off_le L b A x x.property) _
       _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * susceptibility L b :=
         tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Site => x ∉ A))
           (fun x => ENNReal.ofReal (attachWeight L A x) * susceptibility L b)
       _ = _ := by
         rw [ENNReal.tsum_mul_right]
         congr 1
         simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
           Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem marginal {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ≥0∞) :
    ∫⁻ p, f p.1 ∂rootedLaw L b = volumeBiased L b f := by
  rw [lintegral_rootedLaw_eq_volumeBiased hb]
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω h => ?_)
  simp only [ENNReal.tsum_set_const, ← mul_assoc, ENNReal.mul_inv_cancel
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h, one_mul]

private noncomputable abbrev err (L : ℕ) (b : ℝ≥0) :=
  finLift fun A => attachRate L b 1 A - 1

private theorem meas_err_sq (L : ℕ) :
    Measurable fun b : ℝ≥0 => volumeBiased L b (fun s => ENNReal.ofReal ((err L b s) ^ 2)) := by
  classical
  let sel (s : Set Site) : Finset Site := if h : s.Finite then h.toFinset else ∅
  have hsel : Measurable sel := by
    apply (measurable_const (a := (∅ : Finset Site))).measurable_of_countable_ne
    refine Set.Countable.ofPred_finite.mono fun s hs => ?_
    by_contra h
    exact hs (by simp [sel, show ¬ s.Finite from h])
  have hm : Measurable (fun p : ℝ≥0 × Finset Site => attachRate L p.1 1 p.2) :=
    measurable_from_prod_countable_left (meas_rate L)
  have he : Measurable fun p : ℝ≥0 × (Bond → Bool) => err L p.1 (cluster p.2 0) := by
    have hk : Measurable (fun p : ℝ≥0 × (Bond → Bool) => cluster p.2 0) :=
      (Bridge.measurable_cluster 0).comp measurable_snd
    have heq : (fun p : ℝ≥0 × (Bond → Bool) => err L p.1 (cluster p.2 0)) = fun p =>
        if (cluster p.2 0).Finite then attachRate L p.1 1 (sel (cluster p.2 0)) - 1 else 0 := by
      funext p
      by_cases h : (cluster p.2 0).Finite <;> simp [err, finLift, sel, h]
    rw [heq]
    exact Measurable.ite (hk Set.Countable.ofPred_finite.measurableSet)
      ((hm.comp (measurable_fst.prodMk (hsel.comp hk))).sub measurable_const) measurable_const
  apply Measurable.div _ (show Monotone (susceptibility L) from fun _ _ h => susceptibility_mono L h).measurable
  apply meas_expect
  exact ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).comp measurable_snd).mul
    ((he.pow_const 2).ennreal_ofReal)

private theorem eta_eq {L : ℕ} {b : ℝ≥0}
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    eta1 L b = volumeBiased L b (fun s => ENNReal.ofReal ((err L b s) ^ 2)) := by
  rw [eta1, hm]
  congr 1
  funext s
  classical
  by_cases h : s.Finite <;> simp [err, finLift, h]

private theorem rate_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L b) (A : Finset Site) :
    0 ≤ attachRate L b 1 A ∧ attachRate L b 1 A ≤ 1 / flowG L b := by
  have hc := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (b : ℝ) < _)
  have ha := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card) (susceptibility_lt_top hb).ne)
    (attach_le hL b A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← chiReal_coe] at ha
  simp only [attachRate, volumeMoment_one, ← chiReal_coe]
  refine ⟨by positivity, ?_⟩
  by_cases h : A.card = 0
  · simp [h, hg.le]
  · have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_div_iff₀ (by positivity) hg).2
    nlinarith [mul_le_mul_of_nonneg_right ha hg.le]

private theorem err_norm {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    let E := fun p : Set Site × Site => (err L b p.1 : ℂ)
    eLpNorm E 2 (rootedLaw L b) = ENNReal.ofReal (Real.sqrt (eta1 L b).toReal) ∧
    Real.sqrt (eta1 L b).toReal ≤ 1 / flowG L b + 1 := by
  let _ := isProbabilityMeasure_rootedLaw hb
  let E := fun p : Set Site × Site => (err L b p.1 : ℂ)
  have he : Measurable E := Complex.continuous_ofReal.measurable.comp
    ((lift_meas _).comp measurable_fst)
  have hbound (p : Set Site × Site) : ‖E p‖ ≤ 1 / flowG L b + 1 := by
    simp only [E, Complex.norm_real, Real.norm_eq_abs, err, finLift]
    split_ifs with h
    · obtain ⟨h₀, h₁⟩ := rate_bound hL hb hg h.toFinset
      rw [abs_le]
      constructor <;> linarith [one_div_nonneg.mpr hg.le]
    · simp only [abs_zero]
      positivity
  have hnorm := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (μ := rootedLaw L b) he.aestronglyMeasurable (Eventually.of_forall hbound)
  rw [measure_univ, ENNReal.one_rpow, one_mul] at hnorm
  have hsq : ∫⁻ p, ‖E p‖ₑ ^ (2 : ℕ) ∂rootedLaw L b = eta1 L b := by
    rw [eta_eq hm, ← marginal hb]
    apply lintegral_congr
    intro p
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [E, sq_abs]
  have hs : eLpNorm E 2 (rootedLaw L b) = eta1 L b ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) he.aestronglyMeasurable]
    norm_num [← hsq]
  have hf : eta1 L b ≠ ⊤ := by
    intro h
    rw [hs, h, ENNReal.top_rpow_of_pos (by norm_num)] at hnorm
    exact ENNReal.ofReal_ne_top (top_unique hnorm)
  rw [← ENNReal.ofReal_toReal hf, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by norm_num), ← Real.sqrt_eq_rpow] at hs
  refine ⟨hs, ?_⟩
  rw [hs] at hnorm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm

private theorem support_shapes (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ p ∂rootedLaw L b, ∃ A : Finset Site, A.Nonempty ∧ (A : Set Site) = p.1 := by
  rw [rootedLaw, Measure.ae_sum_iff]
  rintro ⟨A, w⟩
  by_cases h : A.Nonempty
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact ⟨A, h, rfl⟩
  · rw [measure_cluster_eq_and_mem, Set.indicator_of_notMem
      (show w ∉ (A : Set Site) from fun hw => h ⟨w, hw⟩)]
    simp

/-- Minkowski's integral inequality for finite shapes under the rooted law.
Each finite sum of shape indicators is a Bochner integral in Lp. -/
private theorem integral_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure ℝ}
    (f : ℝ → Finset Site → ℝ) (g : Finset Site → ℝ) (j : ℝ → ℝ) (hj : Integrable j ν)
    (hfj : ∀ᵐ t ∂ν, eLpNorm (fun q : Set Site × Site => finLift (f t) q.1) p (rootedLaw L b)
      ≤ ENNReal.ofReal (j t) ∧ 0 ≤ j t)
    (hfg : ∀ A : Finset Site, A.Nonempty → Integrable (fun t => f t A) ν ∧
      g A = ∫ t, f t A ∂ν) :
    eLpNorm (fun q : Set Site × Site => finLift g q.1) p (rootedLaw L b) ≤
      ENNReal.ofReal (∫ t, j t ∂ν) := by
  classical
  let μ := rootedLaw L b
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_rootedLaw hb
  let I := {A : Finset Site // A.Nonempty}
  let S (A : I) := {q : Set Site × Site | q.1 = (A.val : Set Site)}
  have hS (A : I) : MeasurableSet (S A) := measurable_fst (measurableSet_singleton _)
  let v (A : I) := indicatorConstLp (μ := μ) p (hS A) (measure_ne_top _ _) (1 : ℝ)
  let u (T : Finset I) (c : Finset Site → ℝ) : Lp ℝ p μ := ∑ A ∈ T, c A.val • v A
  have hu (T : Finset I) (c : Finset Site → ℝ) :
      ∀ᵐ q ∂μ, ∀ A : I, (A.val : Set Site) = q.1 →
        u T c q = if A ∈ T then c A.val else 0 := by
    have hw (i : I) : (⇑(c i.val • v i) : Set Site × Site → ℝ) =ᵐ[μ]
        fun q => if q.1 = (i.val : Set Site) then c i.val else 0 := by
      filter_upwards [Lp.coeFn_smul (c i.val) (v i),
        (indicatorConstLp_coeFn (p := p) (μ := μ) (hs := hS i)
          (hμs := measure_ne_top _ _) (c := (1 : ℝ)))] with q hq hi
      rw [hq]
      change c i.val * v i q = _
      change v i q = _ at hi
      rw [hi]
      by_cases h : q.1 = (i.val : Set Site) <;> simp [S, Set.indicator, h]
    filter_upwards [Lp.coeFn_finsetSum T (fun i => c i.val • v i), ae_all_iff.2 hw] with q hq hi
    intro A hA
    change (∑ i ∈ T, c i.val • v i) q = _
    rw [hq]
    simp only [Finset.sum_apply, hi, ← hA, Finset.coe_inj, ← Subtype.ext_iff, Finset.sum_ite_eq]
  have hlim : ∀ᵐ q ∂μ, Tendsto (fun T : Finset I => u T g q) atTop (𝓝 (finLift g q.1)) := by
    filter_upwards [support_shapes L b, ae_all_iff.2 (fun T : Finset I => hu T g)] with q hq huq
    obtain ⟨A, ha, he⟩ := hq
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_finset_mem_atTop (⟨A, ha⟩ : I)] with T hT
    change (⟨A, ha⟩ : I) ∈ T at hT
    rw [huq T ⟨A, ha⟩ he, ite_eq_left hT, ← he, finLift_coe]
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter (Finset I))) _ (fun T => Lp.aestronglyMeasurable (u T g))
    ((lift_meas g).comp measurable_fst).aestronglyMeasurable hlim
  apply Eventually.of_forall
  intro T
  have hsum : u T g = ∫ t, u T (f t) ∂ν := by
    simp only [u]
    rw [integral_finsetSum T (fun i _ => ((hfg i.val i.property).1.smul_const (v i)))]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul_const, (hfg i.val i.property).2]
  rw [← Lp.eNorm_def, hsum, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply norm_integral_le_of_norm_le hj
  filter_upwards [hfj] with t ht
  apply (ENNReal.ofReal_le_ofReal_iff ht.2).mp
  rw [ofReal_norm, Lp.eNorm_def]
  apply le_trans _ ht.1
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable (u T (f t)))
  filter_upwards [support_shapes L b, hu T (f t)] with q hq he
  obtain ⟨A, hA, hq⟩ := hq
  rw [he ⟨A, hA⟩ hq, ← hq, finLift_coe]
  split_ifs <;> simp

private theorem projected_bound (L : ℕ) (s : ℝ≥0) (w : ℝ) (hw : 0 ≤ w) (p : ℝ≥0∞)
    (P : Finset Site → ℝ) (Pc : Finset Site → ℂ) (hP : ∀ A, Pc A = (P A : ℂ)) :
    eLpNorm (fun q : Set Site × Site => finLift (fun A => w * P A) q.1) p (rootedLaw L s) ≤
      ENNReal.ofReal w * eLpNorm (fun q : Set Site × Site => finLift Pc q.1) p (rootedLaw L s) := by
  rw [show ENNReal.ofReal w = ‖w‖ₑ by rw [← ofReal_norm, Real.norm_of_nonneg hw],
    ← eLpNorm_const_smul]
  apply eLpNorm_mono ((lift_meas _).comp measurable_fst).aestronglyMeasurable
  intro q
  change ‖finLift _ q.1‖ ≤ ‖w • finLift Pc q.1‖
  classical
  by_cases h : q.1.Finite <;> simp [finLift, h, hP, norm_mul]

end Auxiliary54

open Auxiliary54

/-- The norms use the cluster marginal of rootedLaw, which is the volume-biased law.
Time integrals are in the intensity coordinate with Jacobian Gχ. -/
theorem future_volume_error_norms_of_inputs
    (h_future_volume_terminal_derivative : ∀ (L : ℕ) (_ : 1 ≤ L) (βs βt : ℝ≥0) (_ : βs ≤ βt)
    (_ : (βt : ℝ≥0∞) < criticalIntensity L),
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
    (h_future_volume_semigroup_mean : ∀ (L : ℕ) (_ : 1 ≤ L) (βs βt : ℝ≥0) (_ : βs ≤ βt)
    (_ : (βt : ℝ≥0∞) < criticalIntensity L),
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
    (h_future_volume_sprinkling : ∀ (κ : ℝ) (_ : κ < 1),
    ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
        let Site := Fin 6 → ℤ
        let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
        let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
        (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
          let term := fun w : Site =>
            (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
          Summable term ∧
          futureJoinProb L βs βt A v ≤
            (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
        (∀ A : Finset Site, A.Nonempty →
          seedSpatialMoment L βs βt 0 A < ⊤ ∧
          D βs βt A ≤ chiReal L βs / chiReal L βt +
            chiReal L βs * ((βt : ℝ) - βs)) ∧
        chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
        Dinf ≤ ENNReal.ofReal (C / flowG L βs))
    (h_moment_generator : ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0)
    (_ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (κ : ℝ) (hκ : κ < 1) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      let Site := Fin 6 → ℤ
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)) := by
  classical
  obtain ⟨K, hK, sprink⟩ := h_future_volume_sprinkling κ hκ
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro L hL s t hst ht hrate
  let μ := rootedLaw L s
  let ν := volume.restrict (Ioc (s : ℝ) (t : ℝ))
  let D (b : ℝ≥0) (A : Finset Site) := (seedSpatialMoment L s b 0 A).toReal
  let w (x : ℝ) := flowG L x * chiReal L x
  let σ (b : ℝ≥0) := Real.sqrt (eta1 L b).toReal
  let J (x : ℝ) := w x * σ x.toNNReal
  let g (A : Finset Site) := D t A - 1
  let law (b : ℝ≥0) := (percolationMeasure L b).prod (percolationMeasure L (b - s))
  let later (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) :=
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let P (b : ℝ≥0) (A : Finset Site) := (chiReal L s / (chiReal L b * A.card)) •
    ∫ q, ((later A q).encard : ℝ≥0∞).toReal • err L b (later A q) ∂law b
  let F (x : ℝ) (A : Finset Site) := w x * P x.toNNReal A
  let B := Real.sqrt K / Real.sqrt (flowG L s)
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.2 hst).trans_lt ht
  have hstR : (s : ℝ) ≤ t := hst
  have hc {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < chiReal L b :=
    chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hG {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < flowG L b := by
    have hm := (h_moment_generator L hL b hb).2.1
    refine lt_of_le_of_ne (flowG_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])) ?_
    intro h
    simp [volumeBiasedReal, finLift, attachRate, h.symm] at hm
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have interior : ∀ᵐ x ∂ν, ∃ b : ℝ≥0, x = (b : ℝ) ∧ s ≤ b ∧ b ≤ t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (s : ℝ)) (b := (t : ℝ)))]
      with x hx
    exact ⟨⟨x, s.coe_nonneg.trans hx.1.le⟩, rfl, hx.1.le, hx.2⟩
  have hvar {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :=
    err_norm hL hb (hG hb) (h_moment_generator L hL b hb).2.1
  have hj : Integrable J ν := by
    let j' := fun x : ℝ => w x * Real.sqrt
      (volumeBiased L x.toNNReal (fun k => ENNReal.ofReal ((err L x.toNNReal k) ^ 2))).toReal
    have hm : Measurable j' := ((meas_G L).mul (meas_chi L)).mul
      (Real.continuous_sqrt.measurable.comp ((meas_err_sq L).ennreal_toReal.comp measurable_real_toNNReal))
    apply (integrable_const ((1 + K) * chiReal L t) (μ := ν)).mono'
    · apply hm.aestronglyMeasurable.congr
      filter_upwards [interior] with x hx
      obtain ⟨b, rfl, -, hbt⟩ := hx
      have hb := (ENNReal.coe_le_coe.2 hbt).trans_lt ht
      simp only [j', J, σ, Real.toNNReal_coe, eta_eq (h_moment_generator L hL b hb).2.1]
    · filter_upwards [interior] with x hx
      obtain ⟨b, rfl, hsb, hbt⟩ := hx
      have hb := (ENNReal.coe_le_coe.2 hbt).trans_lt ht
      have hg := hG hb
      have hχ := hc hb
      have hGG := (sprink L hL b b le_rfl hb (fun a hba hab =>
        hrate a (hsb.trans hba) (hab.trans hbt))).2.2.1
      simp only [sub_self, mul_zero, add_zero, div_self hχ.ne', le_div_iff₀ hg, one_mul] at hGG
      have hct : chiReal L b ≤ chiReal L t := by
        rw [chiReal_coe, chiReal_coe]
        exact ENNReal.toReal_mono (susceptibility_lt_top ht).ne (susceptibility_mono L hbt)
      simp only [J, w, σ, Real.toNNReal_coe, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hg.le hχ.le) (Real.sqrt_nonneg _))]
      calc _ ≤ (flowG L b * chiReal L b) * (1 / flowG L b + 1) :=
             mul_le_mul_of_nonneg_left (hvar hb).2 (mul_nonneg hg.le hχ.le)
           _ = (1 + flowG L b) * chiReal L b := by field_simp
           _ ≤ _ := mul_le_mul (by linarith) hct hχ.le (by linarith)
  have hfg (A : Finset Site) (hA : A.Nonempty) :
      Integrable (fun x => F x A) ν ∧ g A = ∫ x, F x A ∂ν := by
    obtain ⟨-, -, hi, he⟩ := h_future_volume_terminal_derivative L hL s t hst ht A hA
    exact ⟨hi.1, he.trans (intervalIntegral.integral_of_le hstR)⟩
  have hboth (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      eLpNorm (fun q : Set Site × Site => finLift (F b) q.1) 1 μ ≤ ENNReal.ofReal (J b) ∧
      eLpNorm (fun q : Set Site × Site => finLift (F b) q.1) 2 μ ≤ ENNReal.ofReal (B * J b) := by
    have hb := (ENNReal.coe_le_coe.2 hbt).trans_lt ht
    let _ := isProbabilityMeasure_rootedLaw hb
    let E (k : Set Site) := (err L b k : ℂ)
    let Pc (A : Finset Site) := (chiReal L s / (chiReal L b * A.card)) •
      ∫ q, ((later A q).encard : ℝ≥0∞).toReal • E (later A q) ∂law b
    let H := eLpNorm (fun q : Set Site × Site => finLift (D b) q.1) ⊤ μ
    have hPc (A : Finset Site) : Pc A = (P b A : ℂ) := by
      simp only [Pc, P, E, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
      congr 1
      rw [← integral_complex_ofReal]
      simp
    have h2 : eLpNorm (fun q : Set Site × Site => E q.1) 2 (rootedLaw L b) =
        ENNReal.ofReal (σ b) := (hvar hb).1
    have h1 := eLpNorm_le_eLpNorm_of_exponent_le (f := fun q : Set Site × Site => E q.1)
      (μ := rootedLaw L b) (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    rw [h2] at h1
    have hw : 0 ≤ w b := mul_nonneg (hG hb).le (hc hb).le
    have hH : H ≤ ENNReal.ofReal (K / flowG L s) :=
      (sprink L hL s b hsb hb (fun a hsa hab => hrate a hsa (hab.trans hbt))).2.2.2
    have hh (p : ℝ≥0∞) (hp : 1 ≤ p) (hE : MemLp (fun q : Set Site × Site => E q.1) p (rootedLaw L b)) :
        eLpNorm (fun q : Set Site × Site => finLift (F b) q.1) p μ ≤
          ENNReal.ofReal (w b) * (H ^ (1 - (p⁻¹).toReal) *
            eLpNorm (fun q : Set Site × Site => E q.1) p (rootedLaw L b)) := by
      simp only [F, Real.toNNReal_coe]
      exact (projected_bound L s (w b) hw p (P b) Pc hPc).trans
        (mul_le_mul_right ((h_future_volume_semigroup_mean L hL s b hsb hb).2.2.2 p hp E hE).2 _)
    have hJ : ENNReal.ofReal (J b) = ENNReal.ofReal (w b) * ENNReal.ofReal (σ b) := by
      simp only [J, Real.toNNReal_coe, ENNReal.ofReal_mul hw]
    constructor
    · have h := hh 1 le_rfl (h1.trans_lt ENNReal.ofReal_lt_top)
      simpa [hJ] using h.trans (by simpa using mul_le_mul_right h1 (ENNReal.ofReal (w b)))
    · have h := hh 2 (by norm_num) (h2.trans_lt ENNReal.ofReal_lt_top)
      have hpow : (1 - (((2 : ℝ≥0∞)⁻¹).toReal)) = 1 / (2 : ℝ) := by norm_num
      rw [hpow, h2] at h
      have hroot : H ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal B := by
        have h := ENNReal.rpow_le_rpow hH (show 0 ≤ 1 / (2 : ℝ) by norm_num)
        rwa [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hK.le (hG hs).le) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_div hK.le] at h
      rw [ENNReal.ofReal_mul hB, hJ]
      exact h.trans (by grw [hroot]; exact (mul_left_comm _ _ _).le)
  have hj₀ : ∀ᵐ x ∂ν, 0 ≤ J x := by
    filter_upwards [interior] with x hx
    obtain ⟨b, rfl, -, hbt⟩ := hx
    have hb := (ENNReal.coe_le_coe.2 hbt).trans_lt ht
    exact mul_nonneg (mul_nonneg (hG hb).le (hc hb).le) (Real.sqrt_nonneg _)
  have hk₁ := integral_bound hs (p := 1) F g J hj (by
    filter_upwards [interior, hj₀] with x hx hx₀
    obtain ⟨b, rfl, hsb, hbt⟩ := hx
    exact ⟨(hboth b hsb hbt).1, hx₀⟩) hfg
  have hk₂ := integral_bound hs (p := 2) F g (fun x => B * J x) (hj.const_mul B) (by
    filter_upwards [interior, hj₀] with x hx hx₀
    obtain ⟨b, rfl, hsb, hbt⟩ := hx
    exact ⟨(hboth b hsb hbt).2, mul_nonneg hB hx₀⟩) hfg
  change IntervalIntegrable J volume (s : ℝ) (t : ℝ) ∧ _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hstR).2 hj, ?_⟩
  change eLpNorm _ 1 μ ≤ ENNReal.ofReal (∫ x in (s : ℝ)..t, J x) ∧
    eLpNorm _ 2 μ ≤ ENNReal.ofReal (Real.sqrt K * (∫ x in (s : ℝ)..t, J x) / Real.sqrt (flowG L s))
  rw [intervalIntegral.integral_of_le hstR]
  rw [integral_const_mul] at hk₂
  exact ⟨hk₁, by simpa only [B, div_mul_eq_mul_div] using hk₂⟩

end Z6
