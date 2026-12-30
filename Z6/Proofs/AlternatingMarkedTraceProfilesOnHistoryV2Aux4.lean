module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
import all Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2Aux
import all Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2Aux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2Aux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux9
import all Z6.Proofs.LeadingMarkedTraceWord
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.UnmarkedRunFrequencyIntegralAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.CappedCycleExcludedEvenShapesAltAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import all Z6.Proofs.PolynomialAttachmentOnInitialHistory
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.PhiBounds

/-! # Assembly of the marked history trace estimates -/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped ENNReal NNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2652.AlternatingMarkedTraceProfilesOnHistory

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion
open Auxiliary2986.LeadingMarkedTraceWord (unitMass unitMass_nonneg continuum_mass shells)
open Auxiliary170 (Shape Site)

private theorem phi_and_ray {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (hφ : |(phi L β θ)⁻¹ - 1 - rescaled L β θ ^ 2/12| ≤ 1)
    (hr : |F22.scalarAttachmentRatio L β θ - 1| ≤ 1) :
    (phi L β θ)⁻¹ ≤ 2 / F22.psiAtFrequency L β θ ∧
      F22.psiAtFrequency L β θ / 2 ≤ phi L β θ ∧
      ‖markRayleigh L β θ‖ ≤ 4 * F22.psiAtFrequency L β θ := by
  let p := phi L β θ
  let y := F22.psiAtFrequency L β θ
  let r := rescaled L β θ
  have hy : y = (1 + r^2/12)⁻¹ := Auxiliary460.psi_eq _
  have hy₀ : 0 < y := by rw [hy]; positivity
  have hp : 0 < p := (phi_bounds hL hb θ).2.2.1.trans_le (phi_bounds hL hb θ).2.2.2
  have hp₁ : p ≤ 1 := (phi_bounds hL hb θ).2.1
  have hpi : p⁻¹ ≤ 2/y := by
    rw [hy, div_inv_eq_mul]
    linarith [(abs_le.mp hφ).2,sq_nonneg r]
  have hpy : y/2 ≤ p := by
    simpa only [inv_div, inv_inv] using inv_anti₀ (inv_pos.mpr hp) hpi
  have hp' : p ≤ 2*y := by
    apply (inv_le_inv₀ (show 0 < 2*y by positivity) hp).mp
    rw [mul_inv, hy, inv_inv]
    have h1 : 1 ≤ p⁻¹ := one_le_inv₀ hp |>.mpr hp₁
    linarith [(abs_le.mp hφ).1]
  have hR : |F22.scalarAttachmentRatio L β θ| ≤ 2 := by
    have hh := abs_le.mp hr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hid : markRayleigh L β θ = ((F22.scalarAttachmentRatio L β θ * phi L β θ : ℝ) : ℂ) := by
    rw [F22.scalarAttachmentRatio,Complex.ofReal_mul,Complex.ofReal_div,(Auxiliary140.sigma_pairing hL hb θ).2,Complex.ofReal_pow]
    change _ / (phi L β θ : ℂ) = _
    field_simp
    rfl
  refine ⟨hpi,hpy,?_⟩
  rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact (mul_le_mul hR hp' hp.le (by norm_num)).trans_eq (by ring)

private theorem chart_bound {L : ℕ} {β : ℝ≥0} {j A : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hj : 0 < j) (_hA : 0 < A)
    (hda : flowLambda L β ≤ A*j) (hz : A*j^(1-6*0.000001:ℝ) ≤ 1)
    (hid : flowLambda L β = continuumC4 *
      (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6))) :
    j ^ (-0.000001 : ℝ) < Real.pi * corrLength L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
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
  have hbad' := pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hξ.le) hbad 6
  apply not_lt_of_ge _ h₂
  have hd₀ : 0 ≤ flowLambda L β := by rw [hid]; positivity
  refine (mul_le_mul hbad' hda hd₀ (by positivity)).trans ?_
  calc
    _ = A * (j ^ ((-0.000001:ℝ) * (6:ℕ)) * j ^ (1:ℝ)) := by
      rw [← Real.rpow_mul_natCast hj.le, Real.rpow_one]
      ac_rfl
    _ ≤ 1 := by rw [← Real.rpow_add hj]; convert hz using 2; norm_num

private noncomputable abbrev modelTailCost (m : ℕ) := (9:ℝ)^m * 12^4 * unitMass * 128

private theorem model_tail {m : ℕ} [NeZero m] (R : Rows m) {p : Profiles m} (hp : R.ProfilesOK p)
    {j : ℝ} (hj : 0 < j) :
    (∫⁻ z in {z | j^(-0.000001:ℝ) < ‖z‖}, ‖R.model p z‖ₑ ∂omegaMeasure) ≤
      ENNReal.ofReal (modelTailCost m*j^(0.000002:ℝ)) := by
  let r := j^(-0.000001:ℝ)
  have h := shells omegaMeasure norm measurable_norm unitMass_nonneg continuum_mass
    (show 0 < r by unfold r; positivity) (show (0:ℝ) ≤ 9^m by positivity)
    (k := 4) (n := 4) le_rfl le_rfl {z | r < ‖z‖} (measurableSet_lt measurable_const measurable_norm)
    (fun z => ‖R.model p z‖ₑ)
  refine (h ?_).trans_eq ?_
  · intro z hz
    refine ⟨hz, ?_⟩
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine ((model_bounds R.a R.b R.J p hp).2 z).trans ?_
    rw [mul_comm, ← show profilePsi z = 1 / (1+‖z‖^2/12) from rfl]
    have hx : 0 ≤ profilePsi z := by unfold profilePsi; positivity
    have hx' : profilePsi z ≤ 1 := by unfold profilePsi; rw [div_le_one (by positivity)]; linarith [sq_nonneg ‖z‖]
    have hr := R.hr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx' (by omega)) (by positivity)
  · unfold modelTailCost r
    rw [show (6 : ℝ) - 2 * (4 : ℕ) = -2 by norm_num,
      ← Real.rpow_mul hj.le, show (-0.000001:ℝ) * -2 = 0.000002 by norm_num]

private theorem point_shape_integrable {m L : ℕ} [NeZero m] {β : ℝ≥0} {j : ℝ}
    (R : Rows m) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hpi : ∀ θ ∈ innerBall L β j, (phi L β θ)⁻¹ ≤ 2 / profilePsi (Auxiliary727.freq L β θ))
    (l : Fin m) (p : Profiles m) (hp : R.ProfilesOK p)
    (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≤ vol L β (R.a l) A) :
    IntegrableOn (shaped L β f (R.other l p)) (innerBall L β j) (nuMeasure L β) := by
  let E := ∑' A : Shape, Auxiliary1208.prob L β A * f A.val
  have hE : E ≠ ⊤ := (scalar_fweight_finite hb (R.a l) f hf).ne
  have hother := R.other_bound l p hp
  have mi : MeasurableSet (innerBall L β j) := Auxiliary2974.UnmarkedRunFrequencyIntegral.radius_measurable ..
  refine (integrable_const (2 * E.toReal * 9^m : ℝ)).mono' ?_ ?_
  · have hs : Measurable (fun θ => score L β θ f) := Measurable.tsum fun A =>
      ((measurable_u hb A.1).eNorm.pow_const (2:ℕ)).const_mul _
    exact (Complex.continuous_ofReal.measurable.comp
      (hs.ennreal_toReal.mul (hother.1.comp (measurable_freq L β)))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := nuMeasure L β) mi] with θ hθ
  let z := Auxiliary727.freq L β θ
  have hy : 0 < profilePsi z := by unfold profilePsi; positivity
  have hy' : profilePsi z ≤ 1 := by unfold profilePsi; rw [div_le_one (by positivity)]; nlinarith
  have hs := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) hE)
    (ENNReal.ofReal_pos.mpr hy).ne') (pf_bound θ z (Auxiliary1208.prob L β) (fun A => f A.val) (hpi θ hθ))
  rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_ofReal hy.le,ENNReal.toReal_ofNat] at hs
  rw [shaped,Complex.norm_real,norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine (mul_le_mul hs (hother.2 z) (norm_nonneg _) (by positivity)).trans ?_
  have hpw : profilePsi z ^ (2*m) ≤ profilePsi z := by
    simpa using pow_le_pow_of_le_one hy.le hy' (show 1 ≤ 2*m by have := NeZero.pos m; omega)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ 2 * E.toReal / profilePsi z)).trans_eq (div_mul_cancel₀ _ hy.ne')

private theorem point_shape_integral {m L : ℕ} [NeZero m] {β : ℝ≥0} {j : ℝ}
    (R : Rows m) (hξ : 0 < corrLength L β) (hchart : j^(-0.000001:ℝ) < Real.pi * corrLength L β)
    (l : Fin m) (p : Profiles m) (f : Finset Site → ℝ≥0∞) :
    (∫ θ in innerBall L β j, shaped L β f (R.other l p) θ ∂nuMeasure L β) / (continuumC4 : ℂ) =
      ((∫ z in {z | ‖z‖ ≤ j^(-0.000001:ℝ)}, R.dom L β l p f z ∂omegaMeasure : ℝ) : ℂ) := by
  have hj := integral_inner_ball hξ _ hchart (R.dom L β l p f)
  have he : shaped L β f (R.other l p) = fun θ => (R.dom L β l p f (Auxiliary727.freq L β θ) : ℂ) := by
    funext θ
    have hh : (fun i => ((Auxiliary727.freq L β θ i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)) = θ := by
      funext i
      simp [Auxiliary727.freq,mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi * corrLength L β ≠ 0), AddCircle.coe_equivIoc]
    dsimp only [shaped,Rows.dom,Rows.other]
    rw [hh]
    congr 1
    ring
  rw [he,integral_complex_ofReal,← Complex.ofReal_div]
  exact congrArg Complex.ofReal hj

private noncomputable abbrev momentConst (Cmom : ℕ → ℝ) :=
  1 + ∑ k ∈ Finset.Icc 1 momentOrder, |Cmom k|

private noncomputable abbrev boundaryConst (c A : ℝ) := A*(c⁻¹)^(3/5:ℝ)

private noncomputable abbrev powerConst (m : ℕ) (c A : ℝ) :=
  (2*(1+A))^(m-2)*((576*216:ℝ)^2+1) + A*A^(m-4)*c^(-(4:ℤ))

private noncomputable abbrev clipConst (m : ℕ) (c A M : ℝ) :=
  ((2*m : ℕ) : ℝ) * ((((M*(4+2*M)*c^(-(3:ℤ)))^(1/2:ℝ))^(m-2)*(A*c^(-(4:ℤ))))/continuumC4) +
  m*(boundaryConst c A*(c⁻¹^2*4)*powerConst m c A/continuumC4)

private noncomputable abbrev physicalConst (m : ℕ) (c A M : ℝ) :=
  clipConst m c A M * (1 + A + A^(1/100:ℝ))

private theorem clip_comparison {L m : ℕ} [NeZero m] {β : ℝ≥0} (R : Rows m)
    {c A M j : ℝ} (hc : 0 < c) (hA : 0 < A) (hM : 0 < M)
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ : (1/2 : ℝ) ≤ β) (hβ₀ : 0 < β) (hξ : 0 < corrLength L β)
    (hj : 0 < j) (hj1 : j ≤ 1) (hd : 0 < flowLambda L β)
    (hdhi : flowLambda L β ≤ A*j) (hd1 : flowLambda L β ≤ 1) (hG : c ≤ flowG L β)
    (hO : OperatorBounds L β j A) (hη : eta1 L β ≤ 1)
    (hV : ∀ k, k+1 ≤ momentOrder → volumeBiased L β (Auxiliary1207.V L β k) ≤ ENNReal.ofReal M)
    (hp : badProb L β ≤ ENNReal.ofReal (boundaryConst c A*flowLambda L β^(59/100:ℝ))) :
    let e i := vol L β (R.a i)
    let o i := vol L β (R.b i)
    Auxiliary1283.pairMass L β e o R.t < ⊤ ∧
      alternatingCycleMeasure L β m (Auxiliary170.degrees R.a R.b) (fun i n => R.t (Auxiliary170.half i) n) =
        (Auxiliary1283.pairMass L β e o R.t).toReal ∧
    ∀ fe fo : Fin m → Finset Site → ℝ≥0∞, (∀ i X, fe i X ≤ e i X) → (∀ i X, fo i X ≤ o i X) →
      (∀ i X (z : Site), fe i (z +ᵥ X) = fe i X) → (∀ i X (z : Site), fo i (z +ᵥ X) = fo i X) →
      Auxiliary1283.pairMass L β fe fo R.t < ⊤ ∧
      ‖((Auxiliary1283.pairMass L β fe fo R.t).toReal : ℂ) -
        (∫ θ, cappedTrace L β R.a R.b fe fo R.t θ ∂nuMeasure L β) / (continuumC4 : ℂ)‖ ≤
        physicalConst m c A M * j + physicalConst m c A M * j^(1/100:ℝ) := by
  intro e o
  have hr := R.hr
  have hm : 704 ≤ m := by omega
  have hi := (Auxiliary1449.counted hm R.a R.b R.t R.J R.hJ R.hn R.hout).2
  obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.mp hi
  obtain ⟨hs, hw, hf, ho, _, _⟩ :=
    fixed_volume hL hb hβ R.a R.b R.t R.ht (fun i => ⟨(R.hab i).1.trans (by omega),
      (R.hab i).2.trans (by omega)⟩) hM hη hV
  have he : Auxiliary1283.pairMass L β e o R.t = Auxiliary170.volumeMass L β R.a R.b R.t := full_rows β R.a R.b R.t
  refine ⟨he ▸ hf, he ▸ ho, ?_⟩
  intro fe fo hfe hfo hse hso
  have hcut := uniform_volume_tail hL hb hβ hd R.a R.b R.t R.ht R.hab i k hik
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2 hc hG hM hA hη hV hO.square
  have hu := hO.integrated_power hm hL hβ₀ hb hξ hj hj1 hA hc hG
  have hB : 0 < boundaryConst c A := by unfold boundaryConst; positivity
  have hU : 0 < powerConst m c A := by unfold powerConst; positivity
  have hbad := exclude_shapes hL hb hβ hη hd hd1 hc hB hU hG hp (by omega) hu hO.global
    R.a R.b R.t R.ht R.hn
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  let Z := clipConst m c A M
  have hZ : 0 ≤ Z := by unfold Z clipConst boundaryConst powerConst; positivity
  have hcut' := hcut.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (show _ ≤ Z by unfold Z clipConst; exact le_add_of_nonneg_right (by positivity))
    hd.le))
  have hbad' := hbad.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (show _ ≤ Z by unfold Z clipConst; exact le_add_of_nonneg_left (by positivity)) (by positivity)))
  obtain ⟨hf',hc'⟩ := physical_comparison hL hb hβ hd R.a R.b R.t R.ht
    hs hw hf hZ hcut' hbad' fe fo hfe hfo hse hso
  refine ⟨hf', hc'.trans ?_⟩
  have hd' : flowLambda L β^(1/100:ℝ) ≤ A^(1/100:ℝ)*j^(1/100:ℝ) := by
    rw [← Real.mul_rpow hA.le hj.le]
    exact Real.rpow_le_rpow hd.le hdhi (by norm_num)
  have h₁ : Z*A ≤ physicalConst m c A M := by
    unfold physicalConst
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_nonneg hA.le (1/100:ℝ)]) hZ
  have h₂ : Z*A^(1/100:ℝ) ≤ physicalConst m c A M := by
    unfold physicalConst
    exact mul_le_mul_of_nonneg_left (by linarith) hZ
  exact add_le_add ((mul_le_mul_of_nonneg_left hdhi hZ).trans (by rw [← mul_assoc]; gcongr))
    ((mul_le_mul_of_nonneg_left hd' hZ).trans (by rw [← mul_assoc]; gcongr))

private noncomputable abbrev scalarConst (c A M : ℝ) :=
  4 + M + A*(c⁻¹)^(0.00002:ℝ) + boundaryConst c A

private noncomputable abbrev modelErrorConst (m : ℕ) (c A M : ℝ) :=
  1 + Auxiliary2986.LeadingMarkedTraceWord.maskConst m (scalarConst c A M) +
    Auxiliary2986.LeadingMarkedTraceWord.innerConst m (scalarConst c A M)

private noncomputable abbrev replacementConst (m : ℕ) (c A M : ℝ) :=
  let D := scalarConst c A M
  2*(2*D*boundaryConst c A + 2*D^2 + D)*9^m*24^4*12^6

private theorem near_comparison {m L : ℕ} [NeZero m] {β : ℝ≥0} {j c A M ε : ℝ}
    (R : Rows m) (h : Data L β j (scalarConst c A M) 1 86400)
    (hc : 0 < c) (hA : 0 < A) (hM : 0 < M)
    (hbad : badProb L β ≤ ENNReal.ofReal (boundaryConst c A*flowLambda L β^(59/100:ℝ)))
    (p : Profiles m) (hp : R.ProfilesOK p) (hε : 0 ≤ ε) (he : Approx R L β j ε p) :
    (∫⁻ θ in innerBall L β j, ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (2*modelErrorConst m c A M*(ε + tol L β)) := by
  let D := scalarConst c A M
  let C := modelErrorConst m c A M
  have hD : 0 < D := h.dp
  have hC : 0 < C := by
    unfold C modelErrorConst Auxiliary2986.LeadingMarkedTraceWord.maskConst
      Auxiliary2986.LeadingMarkedTraceWord.innerConst Auxiliary2986.LeadingMarkedTraceWord.allowance
    positivity
  have hBD : boundaryConst c A ≤ D := by
    unfold D scalarConst
    exact le_add_of_nonneg_left (by positivity)
  have hdp : 0 ≤ flowLambda L β := h.hd.le
  have hmask : 0 ≤ Auxiliary2986.LeadingMarkedTraceWord.maskConst m (scalarConst c A M) := by
    unfold Auxiliary2986.LeadingMarkedTraceWord.maskConst
    positivity
  have hinner : 0 ≤ Auxiliary2986.LeadingMarkedTraceWord.innerConst m (scalarConst c A M) := by
    unfold Auxiliary2986.LeadingMarkedTraceWord.innerConst Auxiliary2986.LeadingMarkedTraceWord.allowance
    positivity
  have hq := h.mask_integral R (hbad.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hBD (Real.rpow_nonneg hdp _))))
  have hi := h.inner_integral one_pos R hε hp he
  apply parent_error R h hC hε p hp
  · refine hq.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hdp _)))
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hinner)
  · refine hi.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg hε (Real.rpow_nonneg hdp _))))
    exact le_add_of_nonneg_left (add_nonneg zero_le_one hmask)

private noncomputable abbrev approximationConst (m : ℕ) (c A M : ℝ) :=
  (2*modelErrorConst m c A M + replacementConst m c A M + 8*24^4*12^6) *
    (1+A^(0.000002:ℝ))

private noncomputable abbrev resultConst (m : ℕ) (c A M : ℝ) :=
  2*physicalConst m c A M + (traceCost m c A + approximationConst m c A M)/continuumC4 +
    modelTailCost m

private structure Local (L : ℕ) (β : ℝ≥0) (j c A M : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hβ : (1/2 : ℝ) ≤ β
  hξ : 0 < corrLength L β
  hj : 0 < j
  hj1 : j ≤ 1
  hc : 0 < c
  hA : 0 < A
  hM : 0 < M
  hdlo : c*j ≤ flowLambda L β
  hdhi : flowLambda L β ≤ A*j
  hd1 : flowLambda L β ≤ 1
  hG : c ≤ flowG L β
  hη : eta1 L β ≤ 1
  hV : ∀ k, k+1 ≤ momentOrder → volumeBiased L β (Auxiliary1207.V L β k) ≤ ENNReal.ofReal M
  hO : OperatorBounds L β j A
  hq : (144+A)*j^(0.000004:ℝ) ≤ 1
  hwide : j^(-0.000001:ℝ) ≤ flowLambda L β^(-1/128:ℝ)
  hchart : j^(-0.000001:ℝ) < Real.pi*corrLength L β
  hbad : badProb L β ≤ ENNReal.ofReal (boundaryConst c A*flowLambda L β^(59/100:ℝ))
  hcomp : ∀ θ ∈ innerBall L β j, Compression L β θ (cutLevel L β)
    (compressionCost c A*flowLambda L β^(1/576:ℝ))
  hopInner : ∀ θ ∈ innerBall L β j,
    F22.operatorProfileError L β θ ≤ ENNReal.ofReal (A*j^(1/288:ℝ))
  hopZero : F22.operatorProfileError L β 0 ≤ 1
  hpi : ∀ θ, rescaled L β θ ≤ 2*j^(-0.000001:ℝ) →
    |(phi L β θ)⁻¹ - 1 - rescaled L β θ ^ 2/12| ≤ 1
  hray : ∀ θ ∈ innerBall L β j, |F22.scalarAttachmentRatio L β θ-1| ≤ 1
  scalar : Data L β j (scalarConst c A M) 1 86400

private theorem Local.pos {L : ℕ} {β : ℝ≥0} {j c A M : ℝ} (h : Local L β j c A M) : 0 < β :=
  NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) h.hβ)

private theorem Local.hd {L : ℕ} {β : ℝ≥0} {j c A M : ℝ} (h : Local L β j c A M) :
    0 < flowLambda L β := (mul_pos h.hc h.hj).trans_le h.hdlo

private theorem Local.approximation {L m : ℕ} [NeZero m] {β : ℝ≥0} {j c A M : ℝ}
    (h : Local L β j c A M) (W : WordData L β m)
    (G : Finset (Fin m)) (hG' : W.S ⊆ G)
    (ho : ∀ i ∈ G, i ∉ W.S → (∀ X, W.o i X ≤ vol L β (W.b i) X) ∧ ∀ n, W.t i n = 1)
    (g : Freq → ℂ) (hi : IntegrableOn g (innerBall L β j) (nuMeasure L β))
    (E : Freq → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a)
    (hE : ∀ θ ∈ innerBall L β j, ‖W.main θ G-g θ‖ₑ ≤ E θ)
    (hI : (∫⁻ θ in innerBall L β j, E θ ∂nuMeasure L β) ≤ ENNReal.ofReal a) :
    ‖(∫ θ, W.trace θ ∂nuMeasure L β) - ∫ θ in innerBall L β j, g θ ∂nuMeasure L β‖ ≤
      traceCost m c A * j^(0.000002:ℝ) + a := by
  have hz := at_zero h.hL h.pos h.hb (by simpa only [ENNReal.ofReal_one] using h.hopZero)
  refine history_comparison W h.hL h.hb h.pos h.hξ h.hj h.hj1 h.hA h.hc h.hdlo h.hdhi
    h.hd1 h.hG h.hO h.hq h.hwide hz ?_ h.hcomp G hG' ho g hi E a ha hE hI
  intro θ hθ
  refine (h.hopInner θ hθ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hx := rpow_rescale h.hj.le h.hd.le h.hc h.hdlo (show (0:ℝ) ≤ 1/288 by norm_num)
  have hA := h.hA
  have hc := h.hc
  refine (mul_le_mul_of_nonneg_left hx hA.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.hd.le _)
  unfold compressionCost
  have hnp : 0 ≤ 4*cpCost (contactCost c A) := by unfold cpCost contactCost; positivity
  linarith

private theorem Local.rescaled_error {L : ℕ} {β : ℝ≥0} {j c A M : ℝ}
    (h : Local L β j c A M) {ε : ℝ} (hε : 0 ≤ ε) :
    ε + tol L β ≤ (1+A^(0.000002:ℝ))*(ε+j^(0.000002:ℝ)) := by
  have hd := h.hd
  have hA := h.hA
  have hj := h.hj
  have hq : tol L β ≤ A^(0.000002:ℝ)*j^(0.000002:ℝ) := by
    unfold tol
    rw [← Real.mul_rpow hA.le hj.le]
    exact Real.rpow_le_rpow hd.le h.hdhi (by norm_num)
  nlinarith [mul_nonneg hε (Real.rpow_nonneg hA.le (0.000002:ℝ)),Real.rpow_nonneg hj.le (0.000002:ℝ)]

private theorem Local.clip {L m : ℕ} [NeZero m] {β : ℝ≥0} {j c A M : ℝ}
    (h : Local L β j c A M) (R : Rows m) :
    let e i := vol L β (R.a i)
    let o i := vol L β (R.b i)
    Auxiliary1283.pairMass L β e o R.t < ⊤ ∧
      alternatingCycleMeasure L β m (Auxiliary170.degrees R.a R.b) (fun i n => R.t (Auxiliary170.half i) n) =
        (Auxiliary1283.pairMass L β e o R.t).toReal ∧
    ∀ fe fo : Fin m → Finset Site → ℝ≥0∞, (∀ i X, fe i X ≤ e i X) → (∀ i X, fo i X ≤ o i X) →
      (∀ i X (z : Site), fe i (z +ᵥ X) = fe i X) → (∀ i X (z : Site), fo i (z +ᵥ X) = fo i X) →
      Auxiliary1283.pairMass L β fe fo R.t < ⊤ ∧
      ‖((Auxiliary1283.pairMass L β fe fo R.t).toReal : ℂ) -
        (∫ θ, cappedTrace L β R.a R.b fe fo R.t θ ∂nuMeasure L β) / (continuumC4 : ℂ)‖ ≤
        physicalConst m c A M * j + physicalConst m c A M * j^(1/100:ℝ) :=
  clip_comparison R h.hc h.hA h.hM h.hL h.hb h.hβ h.pos h.hξ h.hj h.hj1 h.hd h.hdhi
    h.hd1 h.hG h.hO h.hη h.hV h.hbad

private theorem mark_shift {L : ℕ} {β : ℝ≥0} (k : ℕ) (X : Finset Site) (z : Site) :
    vol L β k (z +ᵥ X) = vol L β k X := by
  simp only [vol,Auxiliary170.volumeMark,normalizedVolume,Set.encard_coe_eq_coe_finsetCard,Finset.card_vadd_finset]

private theorem result_pos (m : ℕ) {c A M : ℝ} (hc : 0 < c) (hA : 0 < A) (hM : 0 < M) :
    0 < resultConst m c A M := by
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hm := unitMass_nonneg
  unfold resultConst physicalConst clipConst powerConst boundaryConst traceCost exteriorCost
    wordCost compressionCost Xcost cpCost contactCost approximationConst modelErrorConst
    replacementConst scalarConst Auxiliary2986.LeadingMarkedTraceWord.maskConst Auxiliary2986.LeadingMarkedTraceWord.innerConst
    Auxiliary2986.LeadingMarkedTraceWord.allowance modelTailCost
  positivity

private theorem combine_six (B T Q t c u : ℝ) :
    B*u+B*u + ((T*u+Q*u)/c + t*u) = (2*B + (T+Q)/c + t)*u := by
  ring

private theorem Local.estimate {L m : ℕ} [NeZero m] {β : ℝ≥0} {j c A M : ℝ}
    (h : Local L β j c A M) (R : Rows m) (ε : ℝ) (hε : 0 ≤ ε)
    (p : Profiles m) (hp : R.ProfilesOK p) (he : Approx R L β j ε p) :
    |alternatingCycleMeasure L β m (Auxiliary170.degrees R.a R.b) (fun i n => R.t (Auxiliary170.half i) n) -
      ∫ z, R.model p z ∂omegaMeasure| ≤ resultConst m c A M * (ε + j^(0.000002:ℝ)) := by
  let g := fun θ => (R.model p (Auxiliary727.freq L β θ) : ℂ)
  let e i := vol L β (R.a i)
  let o i := vol L β (R.b i)
  let B := physicalConst m c A M
  let T := traceCost m c A
  let Q := approximationConst m c A M
  let C := resultConst m c A M
  let u := ε+j^(0.000002:ℝ)
  have hA := h.hA
  have hc := h.hc
  have hM := h.hM
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hB : 0 ≤ B := by unfold B physicalConst clipConst powerConst boundaryConst; positivity
  have hT : 0 ≤ T := by unfold T traceCost exteriorCost wordCost compressionCost contactCost cpCost Xcost; positivity
  have hu : 0 ≤ u := add_nonneg hε (Real.rpow_nonneg h.hj.le _)
  have hR := R.hr
  have hi := integrable_model (by omega) R.a R.b R.J p hp
  have hgi : IntegrableOn g (innerBall L β j) (nuMeasure L β) :=
    (integrable_model_comp _ _ (measurable_freq L β) R.a R.b R.J p hp).integrableOn
  obtain ⟨W, hw, hs, ho, hm⟩ := R.main_eq h.hd e (fun _ _ => le_rfl)
    (fun i => mark_shift (R.a i))
  have hp' := near_comparison R h.scalar hc hA hM h.hbad p hp hε he
  let a := 2*modelErrorConst m c A M*(ε+tol L β)
  have ha : 0 ≤ a := by
    unfold a modelErrorConst Auxiliary2986.LeadingMarkedTraceWord.maskConst Auxiliary2986.LeadingMarkedTraceWord.innerConst
      Auxiliary2986.LeadingMarkedTraceWord.allowance scalarConst boundaryConst
    have := h.hd
    positivity
  have hI := h.approximation W R.Jᶜ hs ho g hgi
    (fun θ => ‖R.parent L β θ - g θ‖ₑ) a ha
    (fun θ _ => (congrArg (fun z => ‖z-g θ‖ₑ) (hm θ)).le) hp'
  rw [hw] at hI
  have hchart := integral_inner_ball h.hξ _ h.hchart (R.model p)
  have htail := model_tail R hp h.hj
  have hNorm := normalized_trace_error (nuMeasure L β) omegaMeasure _ _
    (measurableSet_le measurable_norm measurable_const) (cappedTrace L β R.a R.b e o R.t)
    (R.model p) (Auxiliary727.freq L β) continuumC4 (T*j^(0.000002:ℝ)+a)
    (modelTailCost m*j^(0.000002:ℝ)) h4
    (by unfold modelTailCost; have := unitMass_nonneg; have := h.hj; positivity) hi hchart hI
    (by simpa only [Set.compl_ofPred, not_le] using htail)
  obtain ⟨_, heq, hclip⟩ := h.clip R
  have hphys := (hclip e o (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun i => mark_shift (R.a i)) (fun i => mark_shift (R.b i))).2
  rw [← heq] at hphys
  have habs := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hphys hNorm)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at habs
  refine habs.trans ?_
  have hsmall {r : ℝ} (hr : (0.000002:ℝ) ≤ r) : j^r ≤ u :=
    (Real.rpow_le_rpow_of_exponent_ge h.hj h.hj1 hr).trans (le_add_of_nonneg_left hε)
  have hmec : 0 ≤ 2*modelErrorConst m c A M := by
    unfold modelErrorConst Auxiliary2986.LeadingMarkedTraceWord.maskConst Auxiliary2986.LeadingMarkedTraceWord.innerConst
      Auxiliary2986.LeadingMarkedTraceWord.allowance
    positivity
  have hrep : 0 ≤ replacementConst m c A M := by
    unfold replacementConst scalarConst boundaryConst
    positivity
  have ha' : a ≤ Q*u := by
    refine (mul_le_mul_of_nonneg_left (h.rescaled_error hε) hmec).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (add_nonneg zero_le_one (Real.rpow_nonneg hA.le _))) hu
    linarith
  have ht : 0 ≤ modelTailCost m := by unfold modelTailCost; have := unitMass_nonneg; positivity
  have h1 : j ≤ u := by simpa only [Real.rpow_one] using hsmall (r := 1) (by norm_num)
  have h2 : j^(1/100:ℝ) ≤ u := hsmall (by norm_num)
  have h3 : j^(0.000002:ℝ) ≤ u := hsmall le_rfl
  have hB1 : B*j ≤ B*u := mul_le_mul_of_nonneg_left h1 hB
  have hB2 : B*j^(1/100:ℝ) ≤ B*u := mul_le_mul_of_nonneg_left h2 hB
  have hT3 : T*j^(0.000002:ℝ) + a ≤ T*u + Q*u := add_le_add (mul_le_mul_of_nonneg_left h3 hT) ha'
  have hdiv : (T*j^(0.000002:ℝ) + a)/continuumC4 ≤ (T*u+Q*u)/continuumC4 :=
    div_le_div_of_nonneg_right hT3 h4.le
  have ht3 : modelTailCost m * j^(0.000002:ℝ) ≤ modelTailCost m * u := mul_le_mul_of_nonneg_left h3 ht
  have hfin : B*u+B*u + ((T*u+Q*u)/continuumC4 + modelTailCost m*u) = C*u :=
    combine_six B T Q (modelTailCost m) continuumC4 u
  calc
    _ ≤ B*u+B*u + ((T*u+Q*u)/continuumC4 + modelTailCost m*u) :=
      add_le_add (add_le_add hB1 hB2) (add_le_add hdiv ht3)
    _ = C*u := hfin

private theorem Local.dominated {L m : ℕ} [NeZero m] {β : ℝ≥0} {j c A M : ℝ}
    (h : Local L β j c A M) (R : Rows m) (ε : ℝ) (hε : 0 ≤ ε)
    (p : Profiles m) (hp : R.ProfilesOK p) (he : Approx R L β j ε p)
    (l : Fin m) (hl : 0 < R.a l) (f : Finset Site → ℝ≥0∞)
    (hf : ∀ X, f X ≤ vol L β (R.a l) X)
    (hfz : ∀ X (z : Site), f (z +ᵥ X) = f X) :
    let e i := if i = l then f else vol L β (R.a i)
    let I := Auxiliary1283.pairMass L β e (fun i => vol L β (R.b i)) R.t
    I < ⊤ ∧
      |I.toReal - ∫ z in {z | ‖z‖ ≤ j^(-0.000001:ℝ)}, R.dom L β l p f z ∂omegaMeasure| ≤
        resultConst m c A M*(ε+j^(0.000002:ℝ)) := by
  intro e I
  have he₁ i X : e i X ≤ vol L β (R.a i) X := by unfold e; split_ifs with h; exact h ▸ hf X; exact le_rfl
  have he₂ i X (z : Site) : e i (z +ᵥ X) = e i X := by
    unfold e; split_ifs; exact hfz X z; exact mark_shift _ _ _
  obtain ⟨W, hw, hs, ho, hm⟩ := R.main_eq h.hd e he₁ he₂
  obtain ⟨hfin, hphys⟩ := (h.clip R).2.2 e (fun i => vol L β (R.b i)) he₁ (fun _ _ => le_rfl)
    he₂ (fun i => mark_shift (R.b i))
  refine ⟨hfin, ?_⟩
  have hA := h.hA
  have hc := h.hc
  have hM := h.hM
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hD := h.scalar.dp
  have hBD : 0 < boundaryConst c A := by unfold boundaryConst; positivity
  let g := shaped L β f (R.other l p)
  let B := physicalConst m c A M
  let T := traceCost m c A
  let Q := approximationConst m c A M
  let D := scalarConst c A M
  let a := 2*(2*D*boundaryConst c A + 2*D^2 + D)*9^m*24^4
  let d := flowLambda L β
  let E θ := ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ +
    ENNReal.ofReal (a*d^(0.00002:ℝ)*major L β θ)
  let u := ε+j^(0.000002:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hd := h.hd
  have hB : 0 ≤ B := by unfold B physicalConst clipConst powerConst boundaryConst; positivity
  have hT : 0 ≤ T := by unfold T traceCost exteriorCost wordCost compressionCost contactCost cpCost Xcost; positivity
  have hQ : 0 ≤ Q := by
    unfold Q approximationConst modelErrorConst replacementConst Auxiliary2986.LeadingMarkedTraceWord.maskConst
      Auxiliary2986.LeadingMarkedTraceWord.innerConst Auxiliary2986.LeadingMarkedTraceWord.allowance
    positivity
  have hu : 0 ≤ u := add_nonneg hε (Real.rpow_nonneg h.hj.le _)
  have hpi θ (hθ : θ ∈ innerBall L β j) :
      (phi L β θ)⁻¹ ≤ 2 / profilePsi (Auxiliary727.freq L β θ) := by
    rw [← Auxiliary727.psi_eq]
    exact (phi_and_ray h.hL h.hb θ (h.hpi θ (hθ.trans (le_mul_of_one_le_left (Real.rpow_nonneg h.hj.le _) (by norm_num))))
      (h.hray θ hθ)).1
  have hE θ (hθ : θ ∈ innerBall L β j) : ‖W.main θ R.Jᶜ-g θ‖ₑ ≤ E θ := by
    rw [hm, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (transfer R h.scalar hBD one_pos h.hbad θ hθ p hp l hl f hf)).trans ?_
    have hmaj : 0 ≤ major L β θ := by unfold major; exact Auxiliary344.profile_nonneg _ _ h.hξ.le θ
    rw [ENNReal.ofReal_add (norm_nonneg _)
      (mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hd.le _)) hmaj), ofReal_norm]
  have hI : (∫⁻ θ in innerBall L β j, E θ ∂nuMeasure L β) ≤ ENNReal.ofReal (Q*u) := by
    have hmeas := (Auxiliary344.continuous_profile (corrLength L β) (-5) h.hξ.le).measurable
    unfold E
    erw [lintegral_add_right _ ((hmeas.const_mul (a*d^(0.00002:ℝ))).ennreal_ofReal)]
    refine (add_le_add (near_comparison R h.scalar hc hA hM h.hbad p hp hε he)
      (major_bound h.hξ (by positivity : 0 ≤ a*d^(0.00002:ℝ)) _)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsmall : d^(0.00002:ℝ) ≤ ε+tol L β :=
      (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)).trans (le_add_of_nonneg_left hε)
    have hC : 0 ≤ 2*modelErrorConst m c A M + a*12^6 := by
      unfold modelErrorConst Auxiliary2986.LeadingMarkedTraceWord.maskConst Auxiliary2986.LeadingMarkedTraceWord.innerConst
        Auxiliary2986.LeadingMarkedTraceWord.allowance
      positivity
    calc
      _ ≤ (2*modelErrorConst m c A M+a*12^6)*(ε+tol L β) := by
        rw [add_mul, mul_right_comm a]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (by positivity))
      _ ≤ (2*modelErrorConst m c A M+a*12^6)*((1+A^(0.000002:ℝ))*u) :=
        mul_le_mul_of_nonneg_left (h.rescaled_error hε) hC
      _ ≤ _ := by
        rw [← mul_assoc]
        have hr : a*12^6 = replacementConst m c A M := rfl
        have hA' : (0:ℝ) ≤ 1+A^(0.000002:ℝ) := add_nonneg zero_le_one (Real.rpow_nonneg hA.le _)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hA') hu
        rw [hr]
        exact le_add_of_nonneg_right (by norm_num)
  have hz := h.approximation W R.Jᶜ hs ho g
    (point_shape_integrable R h.hb hpi l p hp f hf) E _ (mul_nonneg hQ hu) hE hI
  rw [hw] at hz
  have hx := physical_bound h4 h.hj h.hj1 hB hT hε hphys (point_shape_integral R h.hξ h.hchart l p f) hz
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ hu)
  unfold resultConst
  exact le_add_of_nonneg_right (by unfold modelTailCost; have := unitMass_nonneg; positivity)

private theorem Local.single_bound {L m : ℕ} [NeZero m] {β : ℝ≥0} {j c A M : ℝ}
    (h : Local L β j c A M) (W : WordData L β m)
    (l : Fin m) (f : Finset Site → ℝ≥0∞) (hf : ∀ X, f X ≤ 1)
    (ho : ∀ i, i ≠ l → i ∈ W.S) (hz : ∀ i, W.a i = 0)
    (hplain : ∀ i, (∀ X, W.o i X ≤ vol L β (W.b i) X) ∧ ∀ n, W.t i n = 1)
    (hcase : (l ∈ W.S ∧ ∀ X, W.e l X = ((f X.1).toReal:ℂ)) ∨ (l ∉ W.S ∧ W.o l = f))
    (x : ℝ≥0∞) (hx : x < ⊤)
    (hphys : ‖(x.toReal:ℂ) - (∫ θ, W.trace θ ∂nuMeasure L β) / (continuumC4:ℂ)‖ ≤
      physicalConst m c A M*j + physicalConst m c A M*j^(1/100:ℝ)) :
    x ≤ ENNReal.ofReal (resultConst m c A M) *
      ((∑' X : Shape, Auxiliary1208.prob L β X * f X.val) + ENNReal.ofReal (j^(0.000002:ℝ))) := by
  let E := ∑' X : Shape, Auxiliary1208.prob L β X * f X.val
  have hE : E ≠ ⊤ := (scalar_fweight_finite h.hb 0 f (by simpa using hf)).ne
  have ht : 0 ≤ j^(0.000002:ℝ) := Real.rpow_nonneg h.hj.le _
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hpi θ (hθ : θ ∈ innerBall L β j) : (phi L β θ)⁻¹ ≤ 2 / profilePsi (Auxiliary727.freq L β θ) := by
    rw [← Auxiliary727.psi_eq]
    exact (phi_and_ray h.hL h.hb θ (h.hpi θ (hθ.trans (le_mul_of_one_le_left (Real.rpow_nonneg h.hj.le _) (by norm_num))))
      (h.hray θ hθ)).1
  have hbnd θ (hθ : θ ∈ innerBall L β j) :
      ‖W.main θ Finset.univ - (0:ℂ)‖ₑ ≤ ENNReal.ofReal (8*24^4*major L β θ)*E := by
    rw [sub_zero]
    apply W.single h.hb h.hξ θ l f ho hz _ (hpi θ hθ)
    rcases hcase with ⟨hl,he⟩ | ⟨hl,he⟩
    · rw [WordData.coeff,ite_eq_left hl,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      refine mul_le_mul' ((ENNReal.ofReal_le_one.mpr (psi_le ..)).trans (by norm_num)) ?_
      refine tsum_le_tsum fun X => mul_le_mul_left (mul_le_mul_right ?_ _) _
      rw [he,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    · refine (mul_le_of_le_one_right' (W.score_one h.hb θ l (hz l))).trans ?_
      rw [WordData.coeff,ite_eq_right hl,eNorm_mul,eNorm_pow,he]
      exact mul_le_mul' (rayleigh_estimate h.hL h.hb θ (h.hray θ hθ)) (bracket_bound h.hb θ f)
  have hc := h.hc
  have hA := h.hA
  have hM := h.hM
  let Q := approximationConst m c A M
  have hQ : 8*24^4*12^6 ≤ Q := by
    unfold Q approximationConst
    have h₁ : 0 ≤ 2*modelErrorConst m c A M + replacementConst m c A M := by
      unfold modelErrorConst replacementConst scalarConst boundaryConst Auxiliary2986.LeadingMarkedTraceWord.maskConst
        Auxiliary2986.LeadingMarkedTraceWord.innerConst Auxiliary2986.LeadingMarkedTraceWord.allowance
      positivity
    exact (le_add_of_nonneg_left h₁).trans
      (le_mul_of_one_le_right (add_nonneg h₁ (by norm_num)) (le_add_of_nonneg_right (by positivity)))
  have hQ' : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hi : (∫⁻ θ in innerBall L β j, ENNReal.ofReal (8*24^4*major L β θ)*E ∂nuMeasure L β) ≤
      ENNReal.ofReal (Q*(E.toReal+j^(0.000002:ℝ))) := by
    rw [lintegral_mul_const' _ _ hE]
    refine (mul_le_mul_left (major_bound h.hξ (by positivity : (0:ℝ) ≤ 8*24^4) _) E).trans ?_
    rw [ENNReal.ofReal_mul hQ'.le,ENNReal.ofReal_add ENNReal.toReal_nonneg ht,ENNReal.ofReal_toReal hE]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hQ) le_self_add
  have hz' := h.approximation W Finset.univ (Finset.subset_univ _) (fun i _ _ => hplain i)
    (fun _ => 0) (by simp) _ _ (by positivity) hbnd hi
  rw [integral_zero] at hz'
  have hB : 0 ≤ physicalConst m c A M := by unfold physicalConst clipConst powerConst boundaryConst; positivity
  have hT : 0 ≤ traceCost m c A := by unfold traceCost exteriorCost wordCost compressionCost contactCost cpCost Xcost; positivity
  have hy := physical_bound h4 h.hj h.hj1 hB hT (show 0 ≤ E.toReal from ENNReal.toReal_nonneg)
    hphys (show (0:ℂ) / (continuumC4:ℂ) = ((0:ℝ):ℂ) by simp) hz'
  rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hy
  have hu := hy.trans (mul_le_mul_of_nonneg_right (show _ ≤ resultConst m c A M by
    unfold resultConst; exact le_add_of_nonneg_right (by unfold modelTailCost; have := unitMass_nonneg; positivity))
    (add_nonneg ENNReal.toReal_nonneg ht))
  have hu' := ENNReal.ofReal_le_ofReal hu
  rwa [ENNReal.ofReal_toReal hx.ne, ENNReal.ofReal_mul (result_pos m hc hA hM).le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ht, ENNReal.ofReal_toReal hE] at hu'

end Z6.Auxiliary2652.AlternatingMarkedTraceProfilesOnHistory
end
