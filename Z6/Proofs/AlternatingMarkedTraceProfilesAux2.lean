module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.GenuineOpenPathSwitchingCounts
import Z6.Proofs.TripleContactPairMoments
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.StoppedGrowthLowerBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation

/-! # Weighted Fourier inversion and integrated errors -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

theorem inner_ball_in_chart {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hd : 0 < flowLambda L β) (hd' : flowLambda L β ≤ 1)
    (hid : flowLambda L β = continuumC4 *
      (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6))) :
    flowLambda L β ^ (-0.000001 : ℝ) < Real.pi * corrLength L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := one_le_chiReal hβ'
  have hχ' : 0 < chiReal L β := lt_of_lt_of_le zero_lt_one hχ
  have hcs := Auxiliary214.cs_two (percolationMeasure L β) (f := fun ω => ((cluster ω 0).encard : ℝ≥0∞))
    (g := fun _ => 1) measurable_encard_cluster.aemeasurable aemeasurable_const
  simp only [mul_one, one_pow, lintegral_const, measure_univ] at hcs
  change susceptibility L β ^ 2 ≤ volumeSecondMoment L β at hcs
  have hχζ : chiReal L β ≤ zetaReal L β := by
    rw [zetaReal, le_div_iff₀ hχ', ← sq, chiReal_coe]
    have htop : volumeSecondMoment L β ≠ ⊤ := by simpa using (volumeSecondMoment_lt_top hβ').ne
    have h := ENNReal.toReal_mono htop hcs
    simpa only [ENNReal.toReal_pow, Real.toNNReal_coe] using h
  have hζ : 1 ≤ zetaReal L β := hχ.trans hχζ
  have h₁ : 1 < Real.pi ^ 6 * continuumC4 := by
    rw [continuumC4, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have hpi3 : 1 < Real.pi^3 := one_lt_pow₀ (lt_trans (by norm_num) Real.pi_gt_three) (by decide)
    nlinarith only [hpi3, sq_nonneg (Real.pi ^ 3 - 1)]
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have h₂ : 1 < (Real.pi * corrLength L β) ^ 6 * flowLambda L β := by
    rw [hid, mul_pow]
    have he : Real.pi ^ 6 * corrLength L β ^ 6 *
        (continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6))) =
        (Real.pi ^ 6 * continuumC4) * (zetaReal L β ^ 2 / chiReal L β) := by
      field_simp
    rw [he]
    apply h₁.trans_le
    apply le_mul_of_one_le_right (by positivity)
    rw [one_le_div hχ']
    nlinarith [mul_nonneg (show 0 ≤ zetaReal L β by linarith) (sub_nonneg.mpr hζ)]
  apply lt_of_not_ge fun hbad => ?_
  have h6 := pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hξ.le) hbad 6
  rw [← Real.rpow_natCast (flowLambda L β ^ (-0.000001 : ℝ)), ← Real.rpow_mul hd.le] at h6
  have h3 : flowLambda L β ^ ((-0.000001 : ℝ) * (6 : ℕ)) ≤ (flowLambda L β)⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd'
    norm_num
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (h6.trans h3) hd.le).trans_eq
    (inv_mul_cancel₀ hd.ne'))) h₂

theorem integral_inner_ball {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (R : ℝ) (hR : R < Real.pi * corrLength L β) (F : Vec → ℝ) :
    let w := fun θ : UnitAddTorus (Fin 6) => WithLp.toLp 2 (fun i => 2 * Real.pi *
      corrLength L β * ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
    (∫ θ in {θ | torusFreqNorm θ * corrLength L β ≤ R}, F (w θ) ∂nuMeasure L β) /
      continuumC4 = ∫ z in {z | ‖z‖ ≤ R}, F z ∂omegaMeasure := by
  intro w
  let ξ := corrLength L β
  let a := 2 * Real.pi * ξ
  have ha : 0 < a := by dsimp [a, ξ]; positivity
  let tor := fun (x : Fin 6 → ℝ) (i : Fin 6) => (x i : UnitAddCircle)
  let D := {x : Fin 6 → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)}
  let s := {θ | torusFreqNorm θ * ξ ≤ R}
  let B := {z : Vec | ‖z‖ ≤ R}
  have hD : MeasurableSet D := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have hs : MeasurableSet s := by
    refine measurableSet_le ?_ measurable_const
    dsimp [torusFreqNorm]
    fun_prop
  have hB : MeasurableSet B := measurableSet_le measurable_norm measurable_const
  have hw (x) (hx : x ∈ D) : w (tor x) = a • WithLp.toLp 2 x := by
    ext i
    change a * (AddCircle.equivIoc 1 (-(1/2:ℝ)) (x i : UnitAddCircle)).val = a * x i
    rw [AddCircle.equivIoc_coe_eq (hx i)]
  have hn (x) (hx : x ∈ D) : torusFreqNorm (tor x) * ξ = ‖a • WithLp.toLp 2 x‖ := by
    have hi (i) : ‖(tor x i)‖ = |x i| := by
      apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      obtain ⟨hl,hu⟩ := hx i
      rw [abs_le]
      norm_num at hl hu ⊢
      exact ⟨hl.le, hu⟩
    simp only [torusFreqNorm, hi, norm_smul, Real.norm_of_nonneg ha.le, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, a, mul_right_comm]
  have hinner : ∀ x : Fin 6 → ℝ, a • WithLp.toLp 2 x ∈ B → x ∈ D := by
    intro x hx i
    change ‖a • WithLp.toLp 2 x‖ ≤ R at hx
    rw [norm_smul, Real.norm_of_nonneg ha.le] at hx
    have hcoord := PiLp.norm_apply_le (WithLp.toLp 2 x) i
    change ‖x i‖ ≤ _ at hcoord
    rw [Real.norm_eq_abs] at hcoord
    have hlt : |x i| < 1/2 := by
      apply (mul_lt_mul_iff_right₀ ha).mp
      have hhalf : a * (1/2) = Real.pi * ξ := by dsimp [a]; ring
      exact (mul_le_mul_of_nonneg_left hcoord ha.le).trans_lt (hx.trans_lt (hhalf ▸ hR))
    exact ⟨(abs_lt.mp hlt).1, by linarith [(abs_lt.mp hlt).2]⟩
  have he : (∫ θ in s, F (w θ)) = (a^6)⁻¹ * ∫ z in B, F z := by
    rw [← integral_indicator hs, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    erw [UnitAddTorus.integral_preimage (d := Fin 6) (s.indicator (fun θ => F (w θ))) (fun _ => -(1/2:ℝ))]
    change (∫ x in D, s.indicator (fun θ => F (w θ)) (tor x)) = _
    calc
      _ = ∫ x in D, B.indicator F (a • WithLp.toLp 2 x) := by
        apply setIntegral_congr_fun hD
        intro x hx
        simp only [s, B, Set.indicator_apply, Set.mem_ofPred_eq, hw x hx, hn x hx]
      _ = ∫ x : Fin 6 → ℝ, B.indicator F (a • WithLp.toLp 2 x) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          Set.indicator_of_notMem (fun h => hx (hinner x h)) _
      _ = ∫ z : Vec, B.indicator F (a • z) :=
        (PiLp.volume_preserving_toLp (Fin 6)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun z : Vec => B.indicator F (a • z))
      _ = _ := by
        rw [Measure.integral_comp_smul_of_nonneg volume (B.indicator F) a (hR := ha.le),
          integral_indicator hB]
        simp
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  change (∫ θ in s, F (w θ) ∂nuMeasure L β) / continuumC4 = ∫ z in B, F z ∂omegaMeasure
  rw [nuMeasure, omegaMeasure, Measure.restrict_smul, Measure.restrict_smul, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, smul_eq_mul, he]
  dsimp [a, ξ]
  field_simp

theorem measurable_vb {X : Type*} [MeasurableSpace X] (L : ℕ) (β : ℝ≥0)
    (F : X → Set Site → ℂ) (hF : ∀ A : Finset Site, Measurable fun x => F x A) :
    Measurable fun x => volumeBiasedComplex L β (fun _ A => F x A) := by
  classical
  let G := fun (p : X × (Bond → Bool)) => ∑' A : Finset Site,
    if cluster p.2 0 = (A : Set Site) then (A.card : ℂ) * F p.1 A else 0
  have hm : Measurable G := by
    refine Measurable.tsum fun A => Measurable.ite
      ((measurableSet_cluster_eq 0 A).preimage measurable_snd)
      (measurable_const.mul ((hF A).comp measurable_fst)) measurable_const
  have he x ω : G (x, ω) = (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F x (cluster ω 0) := by
    by_cases h : (cluster ω 0).Finite
    · let A := h.toFinset
      have hA : (A : Set Site) = cluster ω 0 := h.coe_toFinset
      rw [← hA]
      unfold G
      rw [tsum_eq_single A]
      · simp only [hA.symm, ite_true, Auxiliary214.encard_toReal_coe, Complex.ofReal_natCast]
      · intro B hB
        exact ite_eq_right (fun eq => hB (Finset.coe_injective (eq.symm.trans hA.symm)))
    · have he : (cluster ω 0).encard = ⊤ := Set.encard_eq_top h
      simp only [he, ENat.toENNReal_top, ENNReal.toReal_top, Complex.ofReal_zero, zero_mul]
      unfold G
      simp only [ite_eq_right (fun (hA : cluster ω 0 = _) => h (hA ▸ Finset.finite_toSet _)), tsum_zero]
  have hm' := (hm.stronglyMeasurable.integral_prod_right' (ν := percolationMeasure L β)).measurable
  simpa only [he, volumeBiasedComplex] using hm'.div_const (chiReal L β : ℂ)

theorem measurable_rayleigh {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : Measurable (markRayleigh L β) := by
  refine (measurable_vb L β (fun θ K => conj (fourierMark θ K) *
    contactOperator L β (fourierMark θ) K) ?_).div (Complex.continuous_ofReal.measurable.comp
      (Auxiliary214.continuous_phi hβ).measurable)
  intro A
  simp_rw [Auxiliary214.contactOperator_fourierMark_eq hL hβ]
  exact ((Complex.continuous_conj.comp (Auxiliary214.continuous_X A)).measurable).mul
    (measurable_const.mul (Measurable.tsum fun y => (mFourier y).continuous.measurable.const_smul (Auxiliary214.coef L β A y : ℂ)))

theorem measurable_u {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    Measurable fun θ => normalizedMark L β θ A := by
  unfold normalizedMark
  exact (Auxiliary214.continuous_X A).measurable.div (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (Auxiliary214.continuous_phi hβ))).measurable

theorem measurable_me {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactMultiplier) : Measurable fun θ => clusterInner L β (normalizedMark L β θ)
      (markedBlock L β g (normalizedMark L β θ)) := by
  apply measurable_vb
  intro A
  apply ((Complex.continuous_conj.measurable.comp (measurable_u hβ A))).mul
  simp only [markedBlock, finLift_coe]
  apply measurable_vb
  intro C
  simp only [finLift_coe]
  exact (Measurable.tsum fun z => measurable_const.mul (measurable_u hβ (z +ᵥ C))).div_const _

theorem trace_integral_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B I : Set X} (hB : MeasurableSet B) (hI : MeasurableSet I) (hIB : I ⊆ B)
    {ι : Type*} (S : Finset ι) (T Q M G : X → ℂ) (W : ι → X → ℂ)
    (mT : Measurable T) (mQ : Measurable Q) (mM : Measurable M) (mW : ∀ j ∈ S, Measurable (W j))
    (iG : IntegrableOn G I μ) (hsum : ∀ x ∈ B, T x = (∑ j ∈ S, W j x) + Q x)
    (a b c d e : ℝ) (ha : (∫⁻ x in Bᶜ, ‖T x‖ₑ ∂μ) ≤ ENNReal.ofReal a)
    (hb : (∑ j ∈ S, ∫⁻ x in B, ‖W j x‖ₑ ∂μ) ≤ ENNReal.ofReal b)
    (hc : (∫⁻ x in B, ‖Q x - M x‖ₑ ∂μ) ≤ ENNReal.ofReal c)
    (hd : (∫⁻ x in I, ‖M x - G x‖ₑ ∂μ) ≤ ENNReal.ofReal d)
    (he : (∫⁻ x in B \ I, ‖M x‖ₑ ∂μ) ≤ ENNReal.ofReal e)
    (hn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e) :
    ‖(∫ x, T x ∂μ) - ∫ x in I, G x ∂μ‖ ≤ a + b + c + d + e := by
  classical
  let g := I.indicator G
  have hgi : Integrable g μ := iG.integrable_indicator hI
  let E := fun x => T x - g x
  have h_out : (∫⁻ x in Bᶜ, ‖E x‖ₑ ∂μ) ≤ ENNReal.ofReal a := by
    refine (setLIntegral_mono' hB.compl fun x hx => ?_).trans ha
    simp only [E, g, Set.indicator_of_notMem (fun hi => hx (hIB hi)), sub_zero, le_refl]
  have hrest : (∫⁻ x in B, ‖M x - g x‖ₑ ∂μ) ≤ ENNReal.ofReal d + ENNReal.ofReal e := by
    rw [← Set.sdiff_union_of_subset hIB, lintegral_union hI Set.disjoint_sdiff_left]
    refine (add_le_add ?_ ?_).trans_eq (add_comm ..)
    · refine (setLIntegral_mono' (hB.diff hI) fun x hx => ?_).trans he
      simp [g, hx.2]
    · refine (setLIntegral_mono' hI fun x hx => ?_).trans hd
      simp [g, hx]
  have h_in : (∫⁻ x in B, ‖E x‖ₑ ∂μ) ≤
      (ENNReal.ofReal b + ENNReal.ofReal c) + (ENNReal.ofReal d + ENNReal.ofReal e) := by
    calc
      _ ≤ ∫⁻ x in B, ((∑ j ∈ S, ‖W j x‖ₑ) + ‖Q x - M x‖ₑ) + ‖M x - g x‖ₑ ∂μ := by
        apply setLIntegral_mono' hB
        intro x hx
        have eq : E x = ((∑ j ∈ S, W j x) + (Q x - M x)) + (M x - g x) := by
          dsimp only [E]; rw [hsum x hx]; abel
        rw [eq]
        exact eNorm_add_le_of_le (eNorm_add_le_of_le (eNorm_sum_le S _) le_rfl) le_rfl
      _ = _ + ∫⁻ x in B, ‖M x - g x‖ₑ ∂μ := lintegral_add_left
        ((Finset.measurable_fun_sum _ fun j hj => (mW j hj).eNorm).add (mQ.sub mM).eNorm) _
      _ ≤ _ := by
        simp only [Pi.add_apply, Pi.sub_apply]
        erw [lintegral_add_right (fun x => ∑ j ∈ S, ‖W j x‖ₑ) (mQ.sub mM).eNorm,
          lintegral_finsetSum S fun j hj => (mW j hj).eNorm]
        exact add_le_add (add_le_add hb hc) hrest
  have hbnd : (∫⁻ x, ‖E x‖ₑ ∂μ) ≤ ENNReal.ofReal (a+b+c+d+e) := by
    rw [← lintegral_add_compl _ hB]
    refine (add_le_add h_in h_out).trans_eq ?_
    obtain ⟨ha',hb',hc',hd',he'⟩ := hn
    rw [ENNReal.ofReal_add (by positivity) he', ENNReal.ofReal_add (by positivity) hd',
      ENNReal.ofReal_add (by positivity) hc', ENNReal.ofReal_add ha' hb']
    ac_rfl
  have hEi : Integrable E μ := ⟨mT.aestronglyMeasurable.sub hgi.1,
    hasFiniteIntegral_iff_eNorm.mpr (hbnd.trans_lt ENNReal.ofReal_lt_top)⟩
  have hTi : Integrable T μ := by simpa only [show E = T - g by rfl, sub_add_cancel] using hEi.add hgi
  rw [← integral_indicator hI, ← integral_sub hTi hgi, ← ENNReal.ofReal_le_ofReal_iff (by obtain ⟨_,_,_,_,_⟩ := hn; positivity), ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans hbnd

theorem normalized_trace_error {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (s : Set X) (t : Set Y) (ht : MeasurableSet t)
    (F : X → ℂ) (G : Y → ℝ) (w : X → Y) (C a b : ℝ) (hC : 0 < C) (hb : 0 ≤ b)
    (hi : Integrable G ν) (hc : (∫ x in s, G (w x) ∂μ) / C = ∫ y in t, G y ∂ν)
    (hF : ‖(∫ x, F x ∂μ) - ∫ x in s, (G (w x) : ℂ) ∂μ‖ ≤ a)
    (hG : (∫⁻ y in tᶜ, ‖G y‖ₑ ∂ν) ≤ ENNReal.ofReal b) :
    ‖(∫ x, F x ∂μ) / (C : ℂ) - ((∫ y, G y ∂ν : ℝ) : ℂ)‖ ≤ a / C + b := by
  have h1 : ‖(∫ x, F x ∂μ) / (C : ℂ) - ((∫ y in t, G y ∂ν : ℝ) : ℂ)‖ ≤ a / C := by
    rw [← hc, Complex.ofReal_div, ← sub_div, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hC]
    exact div_le_div_of_nonneg_right (by simpa only [integral_complex_ofReal] using hF) hC.le
  have h2 : ‖((∫ y in tᶜ, G y ∂ν : ℝ) : ℂ)‖ ≤ b := by
    rw [Complex.norm_real, ← ENNReal.ofReal_le_ofReal_iff hb, ofReal_norm]
    exact (eNorm_integral_le_lintegral_eNorm _).trans hG
  rw [← integral_add_compl ht hi, Complex.ofReal_add, ← sub_sub]
  exact (norm_sub_le ..).trans (add_le_add h1 h2)

theorem cycle_trace_rate {lam ε : ℝ} {n r q : ℕ}
    (hlam : 0 < lam) (hu : lam ≤ 1) (he : 0 ≤ ε) (hn : n ≤ 4) (hq : q ≤ 3)
    (hr : 4 * n + 1408 ≤ r) (B X W M c : ℝ) (hc : 0 < c)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hW : 0 ≤ W) (hM : 0 ≤ M) :
    B * lam + B * lam ^ (1/100:ℝ) +
      (X * lam ^ (1/100:ℝ) + W * lam ^ (1/576 - (n:ℝ)/28800) +
       M * lam ^ (59/200 - 7/128 - (n:ℝ)/28800) + M * (ε + lam ^ (0.00002:ℝ)) +
       M * (lam ^ (-0.000001:ℝ)) ^ (6 - 2*((r - n - 2*q : ℕ):ℝ))) / c +
      M * (lam ^ (-0.000001:ℝ)) ^ (6 - 2*((r - n - 2*q : ℕ):ℝ)) ≤
      (1 + c⁻¹) * (1 + 2*B + X + W + 3*M) * (ε + lam ^ (0.000002:ℝ)) := by
  let e := ε + lam ^ (0.000002:ℝ)
  have he' : 0 ≤ e := by dsimp [e]; positivity
  have pow_le {p : ℝ} (hp : 0.000002 ≤ p) : lam ^ p ≤ e :=
    (Real.rpow_le_rpow_of_exponent_ge hlam hu hp).trans (le_add_of_nonneg_left he)
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have hh : 1398 ≤ r - n - 2*q := by omega
  have hh' : (1398:ℝ) ≤ ((r - n - 2*q : ℕ) : ℝ) := by exact_mod_cast hh
  have p₁ : lam ≤ e := by simpa only [Real.rpow_one] using pow_le (p := 1) (by norm_num)
  have p₂ := pow_le (p := 1/100) (by norm_num)
  have p₃ := pow_le (p := 1/576 - (n:ℝ)/28800) (by linarith)
  have p₄ := pow_le (p := 59/200 - 7/128 - (n:ℝ)/28800) (by linarith)
  have p₅ : ε + lam ^ (0.00002:ℝ) ≤ e := add_le_add_right
    (Real.rpow_le_rpow_of_exponent_ge hlam hu (by norm_num)) ε
  have p₆ : (lam ^ (-0.000001:ℝ)) ^ (6 - 2*((r - n - 2*q : ℕ):ℝ)) ≤ e := by
    rw [← Real.rpow_mul hlam.le]
    apply pow_le
    linarith
  calc
    _ ≤ B*e + B*e + (X*e + W*e + M*e + M*e + M*e)/c + M*e := by gcongr
    _ ≤ _ := by
      change _ ≤ (1+c⁻¹)*(1+2*B+X+W+3*M)*e
      rw [div_eq_mul_inv]
      have hc' := inv_nonneg.mpr hc.le
      calc
        _ = (2*B + (X+W+3*M)*c⁻¹ + M)*e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hB hc']) he'

theorem raw_rows {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :
    let g := ContactGraph.cycle m
    exposureSum L β g (Auxiliary170.even 0)
      (fun ω A => ∀ i, if g.odd i then (A i : Set Site) ∈
        clustersOff (g.evenNeighbourUnion A i) (ω (some i)) else (A i : Set Site) ∈ clusters (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i)) else ω (some i))
      (fun _ => 0) (fun η A ℓ _ => ∏ i : Fin (2*m),
        if g.odd i then fo (Auxiliary170.half i) (A i) *
          (t (Auxiliary170.half i) (pivotalDist (η i) (ℓ ((finRotate (2*m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
        else fe (Auxiliary170.half i) (A i)) =
    Auxiliary170.raw L β (fun _ => 0)
      (fun i => if g.odd i then fo (Auxiliary170.half i) else fe (Auxiliary170.half i)) t := by
  intro g
  unfold Auxiliary170.raw
  congr 1
  funext η A ℓ v
  exact Finset.prod_congr rfl fun i _ => by
    by_cases hi : g.odd i = true <;> simp [Auxiliary170.rowTest, hi, g]
theorem ordinary_eq_raw {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) (hz : 0 < zetaReal L β) (hU : 0 ≤ cycleUnitU L β (2*m)) :
    alternatingCycleMeasure L β m (Auxiliary170.degrees a b) (fun i n => t (Auxiliary170.half i) n) =
    (Auxiliary170.raw L β (fun _ => 0) (fun i => Auxiliary170.volumeMark L β (Auxiliary170.degrees a b i)) t /
      ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))).toReal := by
  have hd : 0 ≤ exposureUnit L β (ContactGraph.cycle m) (fun _ => 0) := by
    change 0 ≤ cycleUnitU L β (2*m) * zetaReal L β ^ _
    positivity
  rw [Auxiliary170.ordinary_raw, Auxiliary170.raw_normalized, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hz.le) _)]
  simp only [exposureUnit, ContactGraph.cycle, ite_true, Finset.sum_const_zero, Nat.cast_zero,
    zero_sub, zpow_sub₀ hz.ne', zpow_natCast, zpow_neg, inv_pow, zpow_ofNat,
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring_nf
  rfl
private theorem measurable_cycle_words {X Y : Type*} [MeasurableSpace X] [Countable Y]
    {m : ℕ} [NeZero m] (p : Y → ℂ) (mark : ℕ → Y → ℂ) (good : Y → Prop) [DecidablePred good]
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (u : X → Y → ℂ)
    (R : X → ℂ) (psi : X → ℝ) (me : X → Fin m → ℂ) (act : X → Fin m → Y → Y → ℂ)
    (mu : ∀ A, Measurable fun x => u x A) (mR : Measurable R) (mP : Measurable psi)
    (mme : ∀ j, Measurable fun x => me x j) (ma : ∀ j A B, Measurable fun x => act x j A B) :
    let scalar := fun x k => ∑' A, p A * conj (u x A) * mark k A * u x A
    let lead := fun x j A B => if j ∈ J then act x j A B else
      (if b j = 0 then ((psi x ^ 2 : ℝ) : ℂ) else R x ^ 2 * scalar x (b j)) * u x A * conj (u x B)
    let tr := fun (H : Fin m → Y → Y → ℂ) => ∑' A : Fin m → Y, ∏ j, p (A j) * H j (A j) (A (j+1))
    (Measurable fun x => tr fun j A B => if good A ∧ good B then mark (a j) A * act x j A B else 0) ∧
    (∀ S : Finset (Fin m), Measurable fun x => tr fun j A B => if good A ∧ good B then mark (a j) A *
      (if j ∈ S then act x j A B - lead x j A B else lead x j A B) else 0) ∧
    Measurable fun x => ∏ j, scalar x (a j) * (if j ∈ J then me x j else
      if b j = 0 then ((psi x ^ 2 : ℝ) : ℂ) else R x ^ 2 * scalar x (b j)) := by
  intro scalar lead tr
  have mz k : Measurable fun x => scalar x k := Measurable.tsum fun A =>
    (((measurable_const.mul (Complex.continuous_conj.measurable.comp (mu A))).mul_const _).mul (mu A))
  have ml j A B : Measurable fun x => lead x j A B := by
    dsimp only [lead]
    split_ifs <;> fun_prop
  have mt (K : X → Fin m → Y → Y → ℂ) (hK : ∀ j A B, Measurable fun x => K x j A B) :
      Measurable fun x => tr (K x) := Measurable.tsum fun A => Finset.measurable_prod _ fun j _ =>
    measurable_const.mul (hK j _ _)
  refine ⟨?_, ?_, Finset.measurable_prod _ ?_⟩
  · refine mt (fun x j A B => if good A ∧ good B then mark (a j) A * act x j A B else 0) ?_
    intro j A B
    split_ifs <;> fun_prop
  · intro S
    refine mt (fun x j A B => if good A ∧ good B then mark (a j) A *
      (if j ∈ S then act x j A B - lead x j A B else lead x j A B) else 0) ?_
    intro j A B
    split_ifs <;> fun_prop
  · intro j _
    split_ifs <;> fun_prop

private theorem weighted_contact_shift (L : ℕ) (β : ℝ≥0)
    (f : Finset Site → ℝ≥0∞) (hf : ∀ E (z : Site), f (z +ᵥ E) = f E)
    (t : ℕ → ℝ≥0) (A C : Finset Site) (z : Site) :
    weightedContact L β f t (z +ᵥ A) (z +ᵥ C) = weightedContact L β f t A C := by
  simp only [← Auxiliary170.image_eq_vadd]
  unfold weightedContact
  rw [← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun E => ?_
  rw [Auxiliary93.translate_apply, Auxiliary170.image_eq_vadd E z, hf, ← Auxiliary170.image_eq_vadd E z]
  congr 1
  let e := (Equiv.addRight z).prodCongr (Equiv.addRight z)
  rw [← e.tsum_eq]
  refine tsum_congr fun l => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have hedge (A C : Finset Site) (l : Auxiliary170.EdgeLabels) :
      Auxiliary170.edgeWeight L (A.image (·+z)) (C.image (·+z)) (e l) = Auxiliary170.edgeWeight L A C l := by
    simp [Auxiliary170.edgeWeight, e]
  unfold Auxiliary170.J
  rw [hedge, hedge, ← Finset.image_union]
  congr 1
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp (Auxiliary170.measurable_offTest ..)]
  exact lintegral_congr (fun ω => Auxiliary170.offTest_shift ..)

private theorem weighted_rows {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (he : ∀ j A (z : Site), fe j (z +ᵥ A) = fe j A) (ho : ∀ j A (z : Site), fo j (z +ᵥ A) = fo j A)
    (t : Fin m → ℕ → ℝ≥0) :
    Auxiliary170.raw L β (fun _ => 0)
      (fun i => if (ContactGraph.cycle m).odd i then fo (Auxiliary170.half i) else fe (Auxiliary170.half i)) t =
      ∑' A : Fin m → Auxiliary170.Shape, ∑' d : Fin m → Site, if ∑ j, d j = 0 then
        ∏ j, Auxiliary170.rootWeight (A j) 0 * (Auxiliary93.shapeProb L β ∅ (A j).val * fe j (A j).val *
          weightedContact L β (fo j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)) else 0 := by
  classical
  let H := fun j (A C : Finset Site) =>
    Auxiliary93.shapeProb L β ∅ A * fe j A * weightedContact L β (fo j) (t j) A C
  have hshift j A C (s : Site) : H j (s +ᵥ A) (s +ᵥ C) = H j A C := by
    have hp := Auxiliary93.shapeProb_shift L β ∅ A s
    simp only [Finset.image_empty] at hp
    dsimp only [H]
    rw [← Auxiliary170.image_eq_vadd A s, hp, Auxiliary170.image_eq_vadd A s, he, weighted_contact_shift L β _ (ho j)]
  rw [← Auxiliary170.reroot_word H hshift, Auxiliary170.raw_formula]
  simp only [pow_zero, mul_one, one_mul]
  let F := fun B : Fin m → Finset Site => if 0 ∈ B 0 then
    (∏ j, H j (B j) (B (j+1))) / ((B 0).card : ℝ≥0∞) else 0
  have even_mark (j : Fin m) : (ContactGraph.cycle m).odd (Auxiliary170.even j) = false := by
    simp [ContactGraph.cycle, Auxiliary170.even]
  have odd_mark (j : Fin m) : (ContactGraph.cycle m).odd (Auxiliary170.odd j) = true := by
    simp [ContactGraph.cycle, Auxiliary170.odd]
  have eh (j : Fin m) : Auxiliary170.half (Auxiliary170.even j) = j := by simp [Auxiliary170.half, Auxiliary170.even]
  have oh (j : Fin m) : Auxiliary170.half (Auxiliary170.odd j) = j := by
    apply Fin.ext
    dsimp [Auxiliary170.half, Auxiliary170.odd]
    omega
  simp only [even_mark, odd_mark, eh, oh, Bool.false_eq_true, ite_false, ite_true]
  change (∑' B, F B) = _
  rw [Auxiliary170.tsum_shape F]
  · refine tsum_congr fun A => ?_
    simp only [F, Auxiliary170.rootWeight, div_eq_mul_inv]
    split_ifs <;> simp [mul_comm]
  · intro B j hj
    simp [F, Finset.prod_eq_zero (f := fun k => H k (B k) (B (k+1)))
      (Finset.mem_univ j) (by simp [H, hj])]

private noncomputable abbrev weightedCoeff (L : ℕ) (β : ℝ≥0)
    (fe fo : Finset Site → ℝ≥0∞) (t : ℕ → ℝ≥0) (A C : Auxiliary170.Shape) (z : Site) :=
  (if 0 ∈ A.val then Auxiliary93.shapeProb L β ∅ A.val * fe A.val *
    weightedContact L β fo t A.val (z +ᵥ C.val) else 0) / C.val.card /
    ENNReal.ofReal ((flowG L β * chiReal L β)^2)

private theorem weighted_coeff_le (L : ℕ) (β : ℝ≥0)
    (fe fo : Finset Site → ℝ≥0∞) (a b : ℕ)
    (he : ∀ A, fe A ≤ Auxiliary170.volumeMark L β a A) (ho : ∀ A, fo A ≤ Auxiliary170.volumeMark L β b A)
    (t : ℕ → ℝ≥0) (A C : Auxiliary170.Shape) (z : Site) :
    weightedCoeff L β fe fo t A C z ≤ Auxiliary170.q L β a b t A C z := by
  unfold weightedCoeff Auxiliary170.q
  apply ENNReal.div_le_div_right
  apply ENNReal.div_le_div_right
  split_ifs
  · exact mul_le_mul' (mul_le_mul_right (he A.val) _)
      (tsum_le_tsum fun E => mul_le_mul_left (ho E) _)
  · rfl

private theorem coeff_fourier {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (fe fo : Finset Site → ℝ≥0∞) (b : ℕ)
    (ho : ∀ A, fo A ≤ Auxiliary170.volumeMark L β b A)
    (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (A C : Auxiliary170.Shape) (z : Site) :
    ((weightedCoeff L β fe fo t A C z).toReal : ℂ) * mFourier z θ =
      ((Auxiliary170.prob L β A).toReal : ℂ) * (fe A.val).toReal *
        (mFourier z θ * markedContactKernel L β (fun η E x y =>
          finLift (fun D => ((fo D).toReal : ℂ)) E * (t (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
            ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)) := by
  rw [weighted_contact_eq hL hb fo b ho t ht]
  simp only [weightedCoeff, Auxiliary170.prob, Auxiliary93.rootProb_eq, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)]
  split_ifs <;> simp only [ENNReal.toReal_mul, ENNReal.toReal_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul]
  rw [← chiReal_coe L β]
  push_cast
  have hcA : (A.val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.property.card_ne_zero
  have hcC : (C.val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.property.card_ne_zero
  have hG : (flowG L β : ℂ) ≠ 0 := by exact_mod_cast (Auxiliary243.flowG_pos hL hb).ne'
  have hχ : (chiReal L β : ℂ) ≠ 0 := by exact_mod_cast (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)).ne'
  field_simp

private theorem weighted_coeff_prod {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0}
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0)
    (A : Fin m → Auxiliary170.Shape) (d : Fin m → Site) :
    (∏ j, weightedCoeff L β (fe j) (fo j) (t j) (A j) (A (j+1)) (d j)) *
        ENNReal.ofReal ((flowG L β * chiReal L β)^(2*m)) =
      ∏ j, Auxiliary170.rootWeight (A j) 0 * (Auxiliary93.shapeProb L β ∅ (A j).val * fe j (A j).val *
        weightedContact L β (fo j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)) := by
  classical
  let V j := Auxiliary93.shapeProb L β ∅ (A j).val * fe j (A j).val *
    weightedContact L β (fo j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)
  let k := ENNReal.ofReal ((flowG L β * chiReal L β)^2)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos hG hχ))).ne'
  have hroot j : Auxiliary170.rootWeight (A j) 0 * V j =
      (if 0 ∈ (A j).val then V j else 0) / (A j).val.card := by
    split_ifs with h <;> simp [Auxiliary170.rootWeight, h, div_eq_mul_inv, mul_comm]
  change _ = ∏ j, Auxiliary170.rootWeight (A j) 0 * V j
  rw [pow_mul, ENNReal.ofReal_pow (sq_nonneg _)]
  simp only [hroot, weightedCoeff, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [show (∏ j, ((A (j+1)).val.card : ℝ≥0∞)⁻¹) = ∏ j, ((A j).val.card : ℝ≥0∞)⁻¹ from
    Equiv.prod_comp (Equiv.addRight (1 : Fin m)) (fun j => ((A j).val.card : ℝ≥0∞)⁻¹)]
  change (_ * _) * k⁻¹ ^ m * k ^ m = _
  rw [mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top, one_pow, mul_one]

private theorem weighted_trace_eq {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β)
    (fe fo : Fin m → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0)
    (a b : Fin m → ℕ) (he : ∀ j A, fe j A ≤ Auxiliary170.volumeMark L β (a j) A)
    (ho : ∀ j A, fo j A ≤ Auxiliary170.volumeMark L β (b j) A)
    (hse : ∀ j A (z : Site), fe j (z +ᵥ A) = fe j A) (hso : ∀ j A (z : Site), fo j (z +ᵥ A) = fo j A)
    (ht : ∀ j n, t j n ≤ 1)
    (hs : ∀ j A C, Summable (Auxiliary170.term L β 0 (b j) (t j) A C))
    (hw : Summable (Auxiliary170.word L β a b t 0)) :
    let g := ContactGraph.cycle m
    let R := Auxiliary170.raw L β (fun _ => 0) (fun i => if g.odd i then fo (Auxiliary170.half i) else fe (Auxiliary170.half i)) t
    let H := fun θ j (A C : Auxiliary170.Shape) => ((fe j A.val).toReal : ℂ) *
      ∑' z : Site, mFourier z θ * markedContactKernel L β (fun η E x y =>
        finLift (fun D => ((fo j D).toReal : ℂ)) E * (t j (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
    (((R / ENNReal.ofReal (exposureUnit L β g (fun _ => 0))).toReal : ℝ) : ℂ) =
      (∫ θ, ∑' A : Fin m → Auxiliary170.Shape, ∏ j, ((Auxiliary170.prob L β (A j)).toReal : ℂ) *
        H θ j (A j) (A (j+1)) ∂nuMeasure L β) / (continuumC4 : ℂ) := by
  classical
  intro g R H
  obtain ⟨hχ, hlam, hξ, hid⟩ := Auxiliary269.stopped_facts hL hb hβ
  have hG := Auxiliary243.flowG_pos hL hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  let Q (A : Fin m → Auxiliary170.Shape) (j : Fin m) (z : Site) :=
    weightedCoeff L β (fe j) (fo j) (t j) (A j) (A (j+1)) z
  let q (A : Fin m → Auxiliary170.Shape) (j : Fin m) (z : Site) :=
    Auxiliary170.q L β (a j) (b j) (t j) (A j) (A (j+1)) z
  have hq A j z : q A j z ≠ ⊤ := Auxiliary170.q_finite hL hb _ _ _ (ht j) _ _ _
  have hle A j z : Q A j z ≤ q A j z := weighted_coeff_le L β (fe j) (fo j) (a j) (b j) (he j) (ho j) _ _ _ _
  have hs' A j : Summable (fun z => (q A j z).toNNReal) := by
    have h := (hs j (A j) (A (j+1))).mul_left
      (((Auxiliary170.prob L β (A j)).toReal : ℂ) * (normalizedVolume L β (A j).val : ℂ)^a j)
    simp_rw [← Auxiliary170.coeff_term hL hb 0 (a j) (b j) (t j) (ht j)] at h
    exact NNReal.summable_coe.mp (Complex.summable_ofReal.mp (by simpa [q, mFourier, ENNReal.coe_toNNReal_eq_toReal] using h))
  have hqword θ A : (∏ j, ∑' z, ((q A j z).toReal : ℂ) * mFourier z θ) = Auxiliary170.word L β a b t θ A := by
    simp only [q, Auxiliary170.coeff_term hL hb θ _ _ _ (ht _) _ _, tsum_mul_left, Auxiliary170.word, mul_assoc]
  have hzero A : ((∏ j, ∑' z, (q A j z).toNNReal : ℝ≥0) : ℂ) = Auxiliary170.word L β a b t 0 A := by
    simpa only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, mul_one, ← Complex.ofReal_tsum, NNReal.coe_tsum, Complex.ofReal_prod,
      NNReal.coe_prod, ENNReal.coe_toNNReal_eq_toReal] using hqword 0 A
  have hw' := NNReal.summable_coe.mp (Complex.summable_ofReal.mp (hw.congr fun A => (hzero A).symm))
  let c := fun A j z => (Q A j z).toNNReal
  have hc A j z : (c A j z : ℝ≥0∞) = Q A j z := ENNReal.coe_toNNReal (ne_top_of_le_ne_top (hq A j z) (hle ..))
  have hcomp A j z : c A j z ≤ (q A j z).toNNReal := by
    exact_mod_cast (by rw [hc, ENNReal.coe_toNNReal (hq A j z)]; exact hle .. :
      (c A j z : ℝ≥0∞) ≤ ((q A j z).toNNReal : ℝ≥0∞))
  have hcs A j : Summable (c A j) := NNReal.summable_of_le (hcomp A j) (hs' A j)
  obtain ⟨_, hf⟩ := Auxiliary170.closed_fourier c hcs
    (NNReal.summable_of_le (fun A => Finset.prod_le_prod fun j _ =>
      (hcs A j).tsum_le_tsum (hcomp A j) (hs' A j)) hw')
  have hword θ A : (∏ j, ∑' z, (c A j z : ℂ) * mFourier z θ) =
      ∏ j, ((Auxiliary170.prob L β (A j)).toReal : ℂ) * H θ j (A j) (A (j+1)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [c, ENNReal.coe_toNNReal_eq_toReal, Q, coeff_fourier hL hb θ _ _ (b j) (ho j) _ (ht j),
      tsum_mul_left, H, mul_assoc]
  simp_rw [hword] at hf
  let S := ∑' p : (Fin m → Auxiliary170.Shape) × (Fin m → Site),
    if ∑ j, p.2 j = 0 then ∏ j, (c p.1 j (p.2 j) : ℝ≥0∞) else 0
  change (S.toReal : ℂ) = _ at hf
  have hR : R = S * ENNReal.ofReal ((flowG L β * chiReal L β)^(2*m)) := by
    dsimp only [R, S]
    rw [weighted_rows L β fe fo hse hso, tsum_prod']
    simp only [← ENNReal.tsum_mul_right, hc, Q, ite_mul, zero_mul, weighted_coeff_prod hG hχ]
  have hden : 0 < exposureUnit L β g (fun _ => 0) := by
    dsimp [g, exposureUnit, ContactGraph.cycle, cycleUnitU]
    positivity
  rw [hR, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hG.le hχ.le) _),
    ENNReal.toReal_ofReal hden.le, Complex.ofReal_div, Complex.ofReal_mul, hf,
    nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hξ.le _), Complex.real_smul]
  simp only [g, exposureUnit, ContactGraph.cycle, ite_true, cycleUnitU, hid, Finset.sum_const_zero, Nat.cast_zero,
    zero_sub, zpow_neg, zpow_ofNat, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv]
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  field_simp (disch := norm_cast; positivity)

private theorem tsum_mask_loss {ι : Type*} (p : ι → Bool)
    (v : ι → ℝ≥0∞) (hv : ∑' x, v x ≠ ⊤) :
    (∑' x, v x) - (∑' x, if p x then v x else 0) = ∑' x, if p x then 0 else v x := by
  have hsplit : (∑' x, v x) =
      (∑' x, if p x then v x else 0) + (∑' x, if p x then 0 else v x) := by
    rw [← tsum_add]
    exact tsum_congr fun x => by by_cases h : p x = true <;> simp [h]
  have hfinite : (∑' x, if p x then v x else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (tsum_le_tsum fun x => by split_ifs <;> simp)
  rw [hsplit, ENNReal.add_sub_cancel_left hfinite]

private theorem masked_raw_loss {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (D : ℝ≥0∞) (p : Fin (2*m) → Finset Site → Bool)
    (f g : Fin (2*m) → Finset Site → ℝ≥0∞) (hfg : ∀ i A, f i A ≤ g i A)
    (hg : Auxiliary170.raw L β (fun _ => 0) g t / D ≠ ⊤) :
    let R := fun u => Auxiliary170.raw L β (fun _ => 0) u t / D
    let cut := fun (u : Fin (2*m) → Finset Site → ℝ≥0∞) i A =>
      if p i A then u i A else 0
    R f - R (cut f) ≤ R g - R (cut g) := by
  classical
  intro R cut
  let pm (A : Auxiliary170.Tuple m) := decide (∀ i, p i (A i) = true)
  let v := fun (u : Fin (2*m) → Finset Site → ℝ≥0∞) (A : Auxiliary170.Tuple m) =>
    (Auxiliary170.atomWeight L β t A * ∏ i, u i (A i)) / D
  have hR u : R u = ∑' A, v u A := by
    rw [show R u = Auxiliary170.raw L β (fun _ => 0) u t / D by rfl, Auxiliary170.raw_atomic]
    simp only [v, pow_zero, one_mul, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have hcut u (A : Auxiliary170.Tuple m) :
      v (cut u) A = if pm A then v u A else 0 := by
    by_cases hA : ∀ i, p i (A i) = true
    · simp [v, pm, cut, hA]
    · obtain ⟨i, hi⟩ := not_forall.mp hA
      simp only [pm, decide_eq_true_eq, hA, ite_false, v]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show cut u i (A i) = 0 by simp [cut, hi])]
      simp
  have hvg : ∑' A, v g A ≠ ⊤ := hR g ▸ hg
  have hv A : v f A ≤ v g A :=
    ENNReal.div_le_div_right (mul_le_mul_right (Finset.prod_le_prod fun i _ => hfg i _) _) _
  have hvf : ∑' A, v f A ≠ ⊤ := ne_top_of_le_ne_top hvg (tsum_le_tsum hv)
  simp_rw [hR, hcut]
  rw [tsum_mask_loss pm _ hvf, tsum_mask_loss pm _ hvg]
  exact tsum_le_tsum fun A => by split_ifs <;> simp [hv A]

private theorem alternating_row_loss {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (t : Fin m → ℕ → ℝ≥0) (D : ℝ≥0∞)
    (pe po : Fin m → Finset Site → Bool)
    (fe fo ge go : Fin m → Finset Site → ℝ≥0∞)
    (he : ∀ j A, fe j A ≤ ge j A) (ho : ∀ j A, fo j A ≤ go j A) :
    let g := ContactGraph.cycle m
    let rows := fun e o (i : Fin (2*m)) => if g.odd i then o (Auxiliary170.half i) else e (Auxiliary170.half i)
    let R := fun e o => Auxiliary170.raw L β (fun _ => 0) (rows e o) t / D
    let E := fun e j A => if pe j A then e j A else 0
    let O := fun o j A => if po j A then o j A else 0
    R ge go ≠ ⊤ → R fe fo - R (E fe) (O fo) ≤ R ge go - R (E ge) (O go) := by
  classical
  intro g rows R E O hf
  let p (i : Fin (2*m)) (A : Finset Site) := if g.odd i then po (Auxiliary170.half i) A else pe (Auxiliary170.half i) A
  have hle i A : rows fe fo i A ≤ rows ge go i A := by
    dsimp only [rows]
    split_ifs
    · exact ho _ _
    · exact he _ _
  have hclip e o : (fun i A => if p i A then rows e o i A else 0) = rows (E e) (O o) := by
    funext i A
    by_cases hi : g.odd i = true <;> simp [p, rows, E, O, hi]
  have h := masked_raw_loss L β t D p (rows fe fo) (rows ge go) hle hf
  let Q := fun u => Auxiliary170.raw L β (fun _ => 0) u t / D
  calc
    _ = R fe fo - Q (fun i A => if p i A then rows fe fo i A else 0) :=
      congrArg (fun u => R fe fo - Q u) (hclip fe fo).symm
    _ ≤ R ge go - Q (fun i A => if p i A then rows ge go i A else 0) := h
    _ = _ := congrArg (fun u => R ge go - Q u) (hclip ge go)

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
