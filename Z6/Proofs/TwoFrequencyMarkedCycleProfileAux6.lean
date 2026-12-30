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
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Defs.Sec6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Proofs.TripleContactPairMoments
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Evolution.AlternatingClusterKernelAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5

/-! # Frequency coordinates and the shape operator -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2984.TwoFrequencyMarkedCycleProfile

private theorem inner_ball_in_chart {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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

private theorem integral_inner_ball {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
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

private theorem frequency_chart_norm {ξ : ℝ} (hξ : 0 ≤ ξ) (p : UnitAddTorus (Fin 6)) :
    let w := fun θ : UnitAddTorus (Fin 6) => WithLp.toLp 2 (fun i => 2 * Real.pi * ξ *
      ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
    ‖w p‖ = torusFreqNorm p * ξ := by
  intro w
  let q (i : Fin 6) := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (p i)).val
  have hq (i : Fin 6) : ‖p i‖ = |q i| := by
    rw [← show (q i : UnitAddCircle) = p i from AddCircle.coe_equivIoc]
    apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
    have hi := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (p i)).property
    rw [abs_one, abs_le]
    exact ⟨hi.1.le, by linarith only [hi.2]⟩
  change ‖(2 * Real.pi * ξ) • WithLp.toLp 2 q‖ = _
  simp only [norm_smul, Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi * ξ by positivity),
    EuclideanSpace.norm_eq, Real.norm_eq_abs, torusFreqNorm, hq]
  ring

private theorem frequency_chart_add {ξ : ℝ} (hξ : 0 < ξ) (p k : UnitAddTorus (Fin 6)) :
    let w := fun θ : UnitAddTorus (Fin 6) => WithLp.toLp 2 (fun i => 2 * Real.pi * ξ *
      ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
    ‖w p‖ + ‖w k‖ < Real.pi * ξ → w (p + k) = w p + w k := by
  intro w hpk
  let q (θ : UnitAddTorus (Fin 6)) (i : Fin 6) := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val
  ext i
  have hcoord (θ : UnitAddTorus (Fin 6)) : |2 * Real.pi * ξ * q θ i| ≤ ‖w θ‖ :=
    PiLp.norm_apply_le (w θ) i
  have hlt : |q p i + q k i| < 1 / 2 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2 * Real.pi * ξ by positivity)).mp
    rw [← abs_of_pos (show 0 < 2 * Real.pi * ξ by positivity), ← abs_mul, mul_add]
    calc
      _ ≤ |2 * Real.pi * ξ * q p i| + |2 * Real.pi * ξ * q k i| := abs_add_le ..
      _ ≤ ‖w p‖ + ‖w k‖ := add_le_add (hcoord p) (hcoord k)
      _ < _ := by rw [abs_of_pos (show 0 < 2 * Real.pi * ξ by positivity)]; linarith only [hpk]
  have hi : q p i + q k i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
    ⟨(abs_lt.mp hlt).1, by linarith only [(abs_lt.mp hlt).2]⟩
  have heq : ((q p i + q k i : ℝ) : UnitAddCircle) = (p + k) i := by
    rw [AddCircle.coe_add]
    exact congrArg₂ (· + ·) AddCircle.coe_equivIoc AddCircle.coe_equivIoc
  have hval : q (p+k) i = q p i + q k i := by
    unfold q at *
    rw [← heq, AddCircle.equivIoc_coe_eq hi]
  change 2 * Real.pi * ξ * q (p+k) i = 2 * Real.pi * ξ * q p i + 2 * Real.pi * ξ * q k i
  rw [hval, mul_add]

private theorem complex_shape_sum {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ)
    (M : ℝ) (hF : ∀ A : Auxiliary170.Shape, ‖F A.val‖ ≤ M) :
    volumeBiasedComplex L β (fun _ A => F A) =
      ∑' A : Auxiliary170.Shape, (Auxiliary170.prob L β A).toReal * F A.val := by
  classical
  let s (A : Auxiliary170.Shape) := {ω : Bond → Bool | cluster ω 0 = (A.val : Set Site)}
  let V (A : Auxiliary170.Shape) := (s A).indicator (fun _ => (A.val.card : ℂ) * F A.val)
  have hm (A) : Measurable (V A) := measurable_const.indicator (measurableSet_cluster_eq 0 A.val)
  have hnorm : ∑' A, ∫⁻ ω, ‖V A ω‖ₑ ∂percolationMeasure L β ≠ ⊤ := by
    have hχ : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hb).ne
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ)
    have he A : (∫⁻ ω, ‖V A ω‖ₑ ∂percolationMeasure L β) =
        (percolationMeasure L β) (s A) * ‖(A.val.card : ℂ) * F A.val‖ₑ := by
      have hsA : MeasurableSet (s A) := measurableSet_cluster_eq 0 A.val
      simp only [V, eNorm_indicator_eq_indicator_eNorm]
      rw [lintegral_indicator_const hsA, mul_comm]
    have hs : (∑' A : Auxiliary170.Shape, Auxiliary170.prob L β A) = 1 := by
      simpa only [Auxiliary170.prob_eval hb, mul_one] using Auxiliary265.volumeBiased_one hb
    rw [← mul_one (ENNReal.ofReal M * susceptibility L β), ← hs, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    rw [he, eNorm_mul, ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    have hval : (susceptibility L β) * Auxiliary170.prob L β A =
        (percolationMeasure L β) (s A) * A.val.card := by
      rw [Auxiliary170.prob, mul_comm, ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' hχ, mul_comm]
    rw [mul_assoc, hval]
    calc
      _ = ENNReal.ofReal ‖F A.val‖ * ((percolationMeasure L β) (s A) * A.val.card) := by
        rw [ofReal_norm]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hF A)) _
  have he : (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)) =ᵐ[percolationMeasure L β]
      fun ω => ∑' A, V A ω := by
    filter_upwards [Auxiliary257.ae_cluster_finite hb] with ω hω
    let A := hω.toFinset
    have hA : (A : Set Site) = cluster ω 0 := hω.coe_toFinset
    have hne : A.Nonempty := ⟨0, by rw [← Finset.mem_coe, hA]; exact mem_cluster_self _ _⟩
    rw [← hA, tsum_eq_single ⟨A, hne⟩]
    · dsimp only [V]
      rw [Set.indicator_of_mem (show ω ∈ s ⟨A, hne⟩ from hA.symm)]
      simp only [Auxiliary214.encard_toReal_coe, Complex.ofReal_natCast]
    · intro B hB
      apply Set.indicator_of_notMem
      intro hmem
      exact hB (Subtype.ext (Finset.coe_injective ((hmem : cluster ω 0 = _).symm.trans hA.symm)))
  rw [volumeBiasedComplex, integral_congr_ae he, integral_tsum (fun A => (hm A).aestronglyMeasurable) hnorm,
    ← tsum_div_const]
  refine tsum_congr fun A => ?_
  rw [show V A = _ by rfl, integral_indicator_const _ (measurableSet_cluster_eq 0 A.val)]
  simp only [Auxiliary170.prob, ENNReal.toReal_div, ENNReal.toReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
    ENNReal.toReal_natCast, Complex.ofReal_natCast, Complex.real_smul, measureReal_def, chiReal_coe]
  ring

private theorem squareSize_pair_bound {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (u v : X → ℂ) :
    ‖Auxiliary77.pairing w u v‖ₑ ≤ Auxiliary170.halfPow (squareSize w u) * Auxiliary170.halfPow (squareSize w v) := by
  unfold Auxiliary77.pairing
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have hh (x) : ‖(w x : ℂ)‖ₑ = ENNReal.ofReal (w x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hw₀ x)]
  have hc (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by simp only [← ofReal_norm, Complex.norm_conj]
  simp only [eNorm_mul, hc, hh]
  let p x := Auxiliary170.halfPow (ENNReal.ofReal (w x))
  have h := Auxiliary170.schwarz (fun x => p x * ‖u x‖ₑ) (fun x => p x * ‖v x‖ₑ)
  simp only [mul_pow, p, Auxiliary170.halfSq, squareSize] at h ⊢
  refine (le_of_eq (tsum_congr fun x => ?_)).trans h
  calc
    _ = (Auxiliary170.halfPow (ENNReal.ofReal (w x))) ^ 2 * ‖u x‖ₑ * ‖v x‖ₑ := by rw [Auxiliary170.halfSq]
    _ = _ := by rw [sq]; ac_rfl

private theorem kernel_square_bound {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (K : X → X → ℂ) (v : X → ℂ) :
    squareSize w (Auxiliary77.operate w K v) ≤ kernelEnergy w K * squareSize w v := by
  change (∑' x, ENNReal.ofReal (w x) * ‖Auxiliary77.operate w K v x‖ₑ ^ 2) ≤
    (∑' x, ∑' y, ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2) * squareSize w v
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  have h := squareSize_pair_bound w hw₀ (fun y => conj (K x y)) v
  simp only [Auxiliary77.pairing, starRingEnd_self_apply, squareSize, ← ofReal_norm, Complex.norm_conj] at h
  have hb := pow_le_pow_left' h 2
  simp only [mul_pow, Auxiliary170.halfSq, ofReal_norm] at hb
  calc
    _ ≤ ENNReal.ofReal (w x) * ((∑' y, ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2) * squareSize w v) :=
      mul_le_mul_right hb _
    _ = _ := by simp only [mul_assoc, ENNReal.tsum_mul_left]

private noncomputable abbrev shapeWeight (L : ℕ) (β : ℝ≥0) (A : Auxiliary170.Shape) :=
  (Auxiliary170.prob L β A).toReal

private theorem prob_ne_top (L : ℕ) (β : ℝ≥0) (A : Auxiliary170.Shape) : Auxiliary170.prob L β A ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'

private theorem shapeWeight_sum {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    HasSum (shapeWeight L β) 1 := by
  have hp : (∑' A : Auxiliary170.Shape, Auxiliary170.prob L β A) = 1 := by
    simpa only [Auxiliary170.prob_eval hb, mul_one] using Auxiliary265.volumeBiased_one hb
  have ht := ENNReal.summable_toReal (hp ▸ ENNReal.one_ne_top)
  have hs := ENNReal.tsum_toReal_eq (prob_ne_top L β)
  rw [hp, ENNReal.toReal_one] at hs
  exact hs ▸ ht.hasSum

private noncomputable def shiftShape (A : Auxiliary170.Shape) (s : Site) : Auxiliary170.Shape :=
  ⟨s +ᵥ A.val, by rw [← Auxiliary170.image_eq_vadd]; exact A.property.image _⟩

private def ShapeCovariant (θ : UnitAddTorus (Fin 6)) (v : Auxiliary170.Shape → ℂ) : Prop :=
  ∀ A s, v (shiftShape A s) = mFourier s θ * v A

private noncomputable abbrev liftShape (v : Auxiliary170.Shape → ℂ) :
    Set Site → ℂ := finLift fun A => if h : A.Nonempty then v ⟨A, h⟩ else 0

private theorem liftShape_apply (v : Auxiliary170.Shape → ℂ) (A : Auxiliary170.Shape) : liftShape v A.val = v A := by
  simp only [liftShape, finLift_coe, dite_eq_left A.property]

private theorem liftShape_covariant {θ : UnitAddTorus (Fin 6)} {v : Auxiliary170.Shape → ℂ}
    (h : ShapeCovariant θ v) : IsCovariant θ (liftShape v) := by
  intro A hA z
  rw [← hA.coe_toFinset, ← Finset.coe_vadd_finset]
  obtain h | hne := hA.toFinset.eq_empty_or_nonempty
  · rw [h, Finset.vadd_finset_empty]
    change liftShape v ((∅ : Finset Site) : Set Site) =
      mFourier z θ * liftShape v ((∅ : Finset Site) : Set Site)
    rw [liftShape, finLift_coe]
    simp only [Finset.not_nonempty_empty, dite_false, mul_zero]
  · change liftShape v (shiftShape ⟨hA.toFinset, hne⟩ z).val =
      mFourier z θ * liftShape v (⟨hA.toFinset, hne⟩ : Auxiliary170.Shape).val
    rw [liftShape_apply, show liftShape v (hA.toFinset : Set Site) = v ⟨hA.toFinset, hne⟩
      from liftShape_apply v ⟨hA.toFinset, hne⟩]
    exact h ⟨hA.toFinset, hne⟩ z

private theorem liftShape_square {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (v : Auxiliary170.Shape → ℂ) :
    volumeBiased L β (fun A => ‖liftShape v A‖ₑ ^ 2) = squareSize (shapeWeight L β) v := by
  have hp (A : Auxiliary170.Shape) : ENNReal.ofReal (shapeWeight L β A) = Auxiliary170.prob L β A :=
    ENNReal.ofReal_toReal (prob_ne_top L β A)
  simp only [squareSize, Auxiliary170.prob_eval hb, liftShape_apply, hp]

private theorem shape_mark_unit {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let u (A : Auxiliary170.Shape) := normalizedMark L β θ A.val
    squareSize (shapeWeight L β) u = 1 := by
  intro u
  have hf := fun (l : ℕ) (b : ℝ≥0) (h : (b : ℝ≥0∞) < criticalIntensity l) => fourier_mark_norm h
  have hφ := (phi_bounds_of_inputs hf hL hb θ).2.2.1.trans_le (phi_bounds_of_inputs hf hL hb θ).2.2.2
  have h1 := Auxiliary265.nsq_normalizedMark hb θ hφ
  unfold Auxiliary265.nsq at h1
  have hp (A : Auxiliary170.Shape) : ENNReal.ofReal (shapeWeight L β A) = Auxiliary170.prob L β A :=
    ENNReal.ofReal_toReal (prob_ne_top L β A)
  simp only [Auxiliary170.prob_eval hb, squareSize, u, hp] at h1 ⊢
  exact h1

private theorem shape_mark_bounded (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    let C := (Real.sqrt (phi L β θ))⁻¹
    0 ≤ C ∧ ∀ A : Set Site, ‖normalizedMark L β θ A‖ ≤ C := by
  intro C
  refine ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), fun A => ?_⟩
  rw [normalizedMark, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change _ ≤ (Real.sqrt (phi L β θ))⁻¹
  rw [← one_div]
  exact div_le_div_of_nonneg_right (Auxiliary265.norm_fourierMark_le θ A) (Real.sqrt_nonneg _)

private theorem shape_projection_action {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (v : Auxiliary170.Shape → ℂ) {M : ℝ} (hv : ∀ A, ‖v A‖ ≤ M) (A : Auxiliary170.Shape) :
    let u (A : Auxiliary170.Shape) := normalizedMark L β θ A.val
    markProjection L β θ (liftShape v) A.val =
      Auxiliary77.operate (shapeWeight L β) (fun A C => u A * conj (u C)) v A := by
  intro u
  obtain ⟨hN, hu⟩ := shape_mark_bounded L β θ
  have hF (C : Auxiliary170.Shape) : ‖conj (u C) * liftShape v C.val‖ ≤ (Real.sqrt (phi L β θ))⁻¹ * M := by
    rw [liftShape_apply, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hu C.val) (hv C) (norm_nonneg _) hN
  rw [markProjection, clusterInner, complex_shape_sum hb _ _ hF]
  simp only [liftShape_apply, Auxiliary77.operate, ← tsum_mul_right]
  refine tsum_congr fun C => ?_
  dsimp only [u, shapeWeight]
  ring

private theorem squareSize_add {X : Type*} (w : X → ℝ) (u v : X → ℂ) :
    squareSize w (fun A => u A + v A) ≤ 2 * (squareSize w u + squareSize w v) := by
  have h A : ‖u A + v A‖ₑ ^ 2 ≤ 2 * (‖u A‖ₑ ^ 2 + ‖v A‖ₑ ^ 2) := by
    simp only [← Auxiliary214.ofReal_norm_sq]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u A) (v A)) 2, sq_nonneg (‖u A‖ - ‖v A‖)]
  simp only [squareSize, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => (mul_le_mul_right (h A) _).trans_eq ?_
  simp only [mul_add, mul_left_comm]

private theorem rankOne_energy {X : Type*} (w : X → ℝ) (u : X → ℂ) :
    kernelEnergy w (fun A B => u A * conj (u B)) = (squareSize w u)^2 := by
  have hconj (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by simp only [← ofReal_norm, Complex.norm_conj]
  unfold kernelEnergy squareSize
  rw [pow_two, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  simp only [eNorm_mul, hconj, mul_pow]
  ac_rfl

private theorem ordinary_row_action {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (v : Set Site → ℂ) (hv : IsCovariant θ v) {N : ℝ}
    (hvN : ∀ A : Auxiliary170.Shape, ‖v A.val‖ ≤ N) (A : Auxiliary170.Shape) :
    markedBlock L β (fun _ _ _ _ => 1) v A.val =
      Auxiliary77.operate (fun A => (Auxiliary170.prob L β A).toReal) (Auxiliary77.kernel L β θ)
        (fun C : Auxiliary170.Shape => v C.val) A := by
  have h := shapeBlock_action hL hb θ (fun _ => (1 : ℂ)) (fun _ => (1 : ℝ≥0)) (fun _ => le_rfl)
    (d := 1) (N := N) (by norm_num) (fun _ => by simp) v hv hvN A
  have h2 := congrFun (block_lift hb (fun _ => (1 : ℂ)) (fun _ => (1 : ℝ≥0))) v
  simp only [NNReal.coe_one, Complex.ofReal_one, mul_one] at h h2
  have hk : shapeBlock L β θ (fun _ => 1) (fun _ => 1) = Auxiliary77.kernel L β θ :=
    funext fun A => funext fun C => shapeBlock_one hb θ A C
  rw [hk, h2] at h
  exact h

private theorem shape_ordinary_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    {ψ C : ℝ} (_hψ₀ : 0 ≤ ψ) (_hC : 0 ≤ C)
    (hwide : ∀ v ∈ clusterHilbert L β θ,
      volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) v A -
        ((ψ^2 : ℝ) : ℂ) * markProjection L β θ v A‖ₑ ^ 2) ≤
        ENNReal.ofReal (C^2) * volumeBiased L β (fun A => ‖v A‖ₑ ^ 2))
    (v : Auxiliary170.Shape → ℂ) (hv : ShapeCovariant θ v) {N : ℝ} (_hN : 0 ≤ N) (hvN : ∀ A, ‖v A‖ ≤ N)
    (hf : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β)
      (Auxiliary77.kernel L β θ) v) ≤
        (2 * (ENNReal.ofReal (C^2) + ENNReal.ofReal (ψ^4))) * squareSize (shapeWeight L β) v := by
  let w := shapeWeight L β
  let u (A : Auxiliary170.Shape) := normalizedMark L β θ A.val
  let B := Auxiliary77.operate w (Auxiliary77.kernel L β θ) v
  let P := Auxiliary77.operate w (fun A C => u A * conj (u C)) v
  have hmem : liftShape v ∈ clusterHilbert L β θ := by
    refine ⟨liftShape_covariant hv, ?_⟩
    change volumeBiased L β (fun A => ‖liftShape v A‖ₑ ^ 2) < ⊤
    rwa [liftShape_square hb]
  have hh := hwide (liftShape v) hmem
  rw [liftShape_square hb] at hh
  rw [Auxiliary170.prob_eval hb] at hh
  have hB (A : Auxiliary170.Shape) : markedBlock L β (fun _ _ _ _ => 1) (liftShape v) A.val = B A := by
    rw [ordinary_row_action hL hb θ _ hmem.1 (N := N) (fun A => by rw [liftShape_apply]; exact hvN A),
      show (fun A : Auxiliary170.Shape => liftShape v A.val) = v from funext (liftShape_apply v)]
  have hP (A : Auxiliary170.Shape) : markProjection L β θ (liftShape v) A.val = P A := shape_projection_action hb θ v hvN A
  simp only [hB, hP] at hh
  have hsq : squareSize w (fun A => B A - (ψ^2 : ℝ) * P A) ≤ ENNReal.ofReal (C^2) * squareSize w v := by
    have hp (A : Auxiliary170.Shape) : ENNReal.ofReal (w A) = Auxiliary170.prob L β A :=
      ENNReal.ofReal_toReal (prob_ne_top L β A)
    simpa only [squareSize, hp] using (show _ ≤ ENNReal.ofReal (C^2) * squareSize w v from hh)
  have hproj : squareSize w P ≤ squareSize w v := by
    refine (kernel_square_bound w (fun _ => ENNReal.toReal_nonneg) _ v).trans_eq ?_
    simp only [rankOne_energy, show squareSize w u = 1 from shape_mark_unit hL hb θ, one_pow, one_mul]
  have hsc : squareSize w (fun A => (ψ^2 : ℝ) * P A) =
      ENNReal.ofReal (ψ^4) * squareSize w P := by
    unfold squareSize
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    rw [eNorm_mul, mul_pow, ← ofReal_norm (((ψ^2 : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ψ), ← ENNReal.ofReal_pow (sq_nonneg ψ), ← pow_mul]
    norm_num [mul_left_comm]

  have hadd := squareSize_add w (fun A => B A - (ψ^2 : ℝ) * P A) (fun A => (ψ^2 : ℝ) * P A)
  simp only [sub_add_cancel, hsc] at hadd
  exact hadd.trans ((mul_le_mul_right (add_le_add hsq (mul_le_mul_right hproj _)) _).trans_eq
    (by rw [← add_mul, mul_assoc]))

end Auxiliary2984.TwoFrequencyMarkedCycleProfile
end Z6
