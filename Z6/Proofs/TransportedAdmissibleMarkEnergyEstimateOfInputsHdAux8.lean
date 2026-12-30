module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.AlternatingExposureBoundaryIdentity
public import Z6.Defs.Sec8
import all Z6.Proofs.BoundedAttachmentFormComponents
import all Z6.Proofs.EntryDeletionOperatorSpectralSupportAux
import all Z6.Proofs.AugmentedProvisionalBoundsAtAllSubcriticalTimes
import all Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.EntryDyadicPositivePiecesAux5
import Z6.Assembly.PhiBounds
import Z6.Bridge.Critical
import Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CenteredContactContractionAux
import all Z6.Proofs.BoundedMarksBoundaryPairing
import Z6.Assembly.BoundedMarksBoundaryPairing
import Z6.Proofs.CenteredContactContractionAux2
import Z6.Proofs.CommonBoundaryWeightForm
public import Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Proofs.EntryDyadicPositivePiecesAux6
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.EntryWalkHeatKernel
import all Z6.Proofs.EntryCoarseSquareStopCloses
import all Z6.Proofs.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.Assembly.StoppedHistoryComparisons
import all Z6.Evolution.StoppedHistoryComparisons
import Z6.Foundations.SmallFrequency
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Assembly.AttachmentNormalization
import all Z6.Proofs.WideBallOperatorProfile
import all Z6.Proofs.WideBallOperatorTail
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.StoppedCoarseOperatorProfile
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MixedContactTranslationKernelBound
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
public import Z6.Proofs.TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux7
public import Z6.Evolution.AlternatingClusterKernel
public import Z6.Proofs.BackwardAdditiveMarkDissipationAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.BackwardAdditiveMarkDissipation
import all Z6.Proofs.BackwardAdditiveMarkDissipationAux
/-!
# The gain bound of the transported mark at one intensity

`gain_instance` combines them with the Cauchy–Schwarz and Young step of the companion file: under
the operator hypothesis of the target, the gain sum of the unprojected or projected mark `F` is at
most `G χ² (‖F‖²/2 + 4 S² c⁻¹ ε)` for a mark bounded by `S`.
-/
public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2342
namespace GS
open Auxiliary265
variable {L : ℕ} {β : ℝ≥0} {θ : Freq} {f : Mark}
open Auxiliary77 (Shape shift attachCandidates weight rep operate)
open Auxiliary831 (gain energy n mass back coeff lift Cov kernel plusR)
/-! ### Contact gain in the anchored shape law -/
theorem energy_sq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) (hf : IsCovariant θ f) : energy L β a (fun A => (A.1.card : ℂ) * f A.1) = susceptibility L β * nsq L β f := by
  have h := Auxiliary120.square_sum hβ (a := a) f fun A => by rw [rep, Auxiliary120.eval_shift hf, norm_mul, Auxiliary77.phase_norm, one_mul]
  change (∑' A : Shape, mass L β a A * ‖(A.1.card : ℂ) * f A.1‖ₑ ^ 2) = susceptibility L β * volumeBiased L β (fun B => ‖f B‖ₑ ^ 2); rw [← h, ← ENNReal.tsum_mul_left]; apply tsum_congr; intro A
  simpa only [Auxiliary831.mass, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne, chiReal_coe] using Auxiliary120.energy_factor (weight L β a A) (chiReal L β) ENNReal.toReal_nonneg ENNReal.toReal_nonneg A.1.card A.2.card_pos.ne' (f A.1)
theorem gain_contact (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site} (ha : Auxiliary77.covariant a) (hf : f ∈ clusterHilbert L β θ) {C : ℝ} (_hC : 0 ≤ C) (hfC : ∀ A : Shape, ‖f A.1‖ ≤ C) :
    (∑' p, gain L β a (fun A => (A.1.card : ℂ) * f A.1) p) = flowG L β * chiReal L β ^ 2 * (clusterInner L β f (contactOperator L β f)).re := by
  let X := flowG L β * chiReal L β ^ 2; let H (A : Shape) := (A.1.card : ℂ) * f A.1; let e (A : Shape) (D : Finset Site) := ((Auxiliary93.edge L β A.1 D).toReal : ℂ) * f D; have he (A : Shape) : Summable (e A) := by
    apply Summable.of_eNorm; refine ne_top_of_le_ne_top (b := ENNReal.ofReal C * ((A.1.card : ℝ≥0∞) * susceptibility L β)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (susceptibility_lt_top hβ).ne)) ?_
    refine le_trans (b := ∑' D, ENNReal.ofReal C * Auxiliary93.edge L β A.1 D) (tsum_le_tsum fun D => ?_) ?_; on_goal 2 => rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (Auxiliary93.edge_row_le hL β A.1) _
    by_cases hD : D.Nonempty
    · dsimp only [e]; rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm (ENNReal.ofReal C)]
      exact mul_le_mul' ENNReal.ofReal_toReal_le (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfC ⟨D,hD⟩))
    · simp [e, Finset.not_nonempty_iff_eq_empty.mp hD, Auxiliary93.edge]
  have hrow (A : Shape) : (∑' D : Shape, e A D.1) = ((flowG L β * chiReal L β * A.1.card : ℝ) : ℂ) * contactOperator L β f A.1 := by
    change (∑' D : ↑{D : Finset Site | D.Nonempty}, e A D.val) = _; rw [tsum_subtype_eq_of_support_subset (s := {D : Finset Site | D.Nonempty}) (f := e A) (by
      intro D hD; by_contra h; exact hD (by simp [e, Finset.not_nonempty_iff_eq_empty.mp h, Auxiliary93.edge]))]
    rw [(Auxiliary93.contact_at hL hβ f (Auxiliary437.cov_finset hf.1) (Auxiliary93.energy_finite hβ f hf.2) A.1).2.2, mul_div_cancel₀]
    · rfl
    · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Auxiliary243.flowG_pos hL hβ).ne' (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)).ne') (Nat.cast_ne_zero.mpr A.2.card_pos.ne'))
  have hhs (A : Shape) : ‖H A‖ₑ ≤ n A * ENNReal.ofReal C := by
    dsimp only [H]; rw [eNorm_mul, ← ofReal_norm (↑(Finset.card _) : ℂ), Complex.norm_natCast, ENNReal.ofReal_natCast, ← ofReal_norm]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfC A)) _
  have hs := (Auxiliary831.finite_terms hL hβ a ENNReal.ofReal_ne_top hhs).1; have hterm (A D : Shape) : gain L β a H (A,D) = (mass L β a A).toReal * A.1.card * (conj (f A.1) * e A D.1).re := by
    change Auxiliary831.Q L β a (A,D) * _ = _; rw [Auxiliary831.Qval hβ ha, Auxiliary831.mass_eq hβ ha]; split_ifs <;> simp [Auxiliary831.R, Auxiliary831.W, Auxiliary831.rate, Auxiliary93.edge, e, H, ENNReal.toReal_mul, ENNReal.toReal_natCast, map_mul, Complex.mul_re]; ring
  have hmm (A : Shape) : (mass L β a A).toReal * (A.1.card : ℝ) ^ 2 = weight L β a A * chiReal L β := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, Auxiliary831.n, ENNReal.toReal_natCast, weight, chiReal_coe] using congrArg ENNReal.toReal (Auxiliary831.mass_n hβ a A)
  have heq (A : Shape) : (∑' D, gain L β a H (A,D)) = X * (weight L β a A * (conj (f A.1) * contactOperator L β f A.1).re) := by
    simp_rw [hterm, tsum_mul_left]; have s := ((he A).subtype (fun D : Finset Site => D.Nonempty)).mul_left (conj (f A.1)); have hm := (Complex.reCLM.hasSum s.hasSum).tsum_eq; change (∑' D : Shape, (conj (f A.1) * e A D.1).re) = _ at hm
    have he' : (∑' D : Shape, conj (f A.1) * e A D.1) = conj (f A.1) * ((flowG L β * chiReal L β * A.1.card : ℝ) : ℂ) * contactOperator L β f A.1 := by rw [tsum_mul_left, hrow]; ring
    change _ = (_ : ℂ).re at hm; rw [hm.trans (congrArg Complex.re he')]; let S := (flowG L β * chiReal L β * A.1.card : ℝ); have eq : (conj (f A.1) * (S : ℂ) * contactOperator L β f A.1).re =
        S * (conj (f A.1) * contactOperator L β f A.1).re := by
      rw [show conj (f A.1) * (S : ℂ) * contactOperator L β f A.1 = (S : ℂ) * (conj (f A.1) * contactOperator L β f A.1) by ring]
      simp [Complex.mul_re]
    change _ * _ * (conj (f A.1) * (S : ℂ) * contactOperator L β f A.1).re = _; rw [eq]
    calc
      _ = ((mass L β a A).toReal * (A.1.card : ℝ)^2) * (flowG L β * chiReal L β * (conj (f A.1) * contactOperator L β f A.1).re) := by dsimp only [S]; ring
      _ = _ := by rw [hmm]; dsimp only [X]; ring
  change (∑' p, gain L β a H p) = _; rw [hs.tsum_prod, tsum_congr heq, tsum_mul_left]; congr 1; have ht := Auxiliary437.contact_fin hL hβ hf.1 hf.2; have htc := Auxiliary437.contact_covariant hL hβ f hf.1 hf.2
  have hsquare (g : Mark) (hc : IsCovariant θ g) (hsq : nsq L β g < ⊤) : Auxiliary77.sqIntegrable (weight L β a) (fun A => g A.1) := by
    apply (Auxiliary120.weighted_square_eq (w := weight L β a) (f := fun A => g A.1) (fun _ => ENNReal.toReal_nonneg) _).1; rw [Auxiliary120.square_sum hβ (a := a) g]
    · exact hsq.ne
    · intro A; rw [rep, Auxiliary120.eval_shift hc, norm_mul, Auxiliary77.phase_norm, one_mul]
  have hs := Auxiliary77.pair_abs (fun _ => ENNReal.toReal_nonneg) (hsquare f hf.1 hf.2) (hsquare (contactOperator L β f) htc ht); have hh := Auxiliary120.anchored_pairing hβ a θ f (contactOperator L β f)
    (Auxiliary120.eval_shift hf.1) (Auxiliary120.eval_shift htc) (hsquare f hf.1 hf.2) (hsquare (contactOperator L β f) htc ht)
  have hh' : HasSum (fun A : Shape => (weight L β a A : ℂ) * conj (f A.1) * contactOperator L β f A.1) (clusterInner L β f (contactOperator L β f)) := by rw [← hh]; exact hs.hasSum
  apply HasSum.tsum_eq; apply (Complex.reCLM.hasSum hh').congr_fun; intro A; simp [Complex.mul_re]; ring

/-- A mark bounded by `S` has `‖g‖² ≤ S²`. -/
theorem nsq_le_of_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Mark} {S : ℝ} (hS : 0 ≤ S)
    (hg : ∀ K, ‖g K‖ ≤ S) : (nsq L β g).toReal ≤ S ^ 2 := by
  have h1 : nsq L β g ≤ ENNReal.ofReal S ^ 2 := by
    calc nsq L β g ≤ volumeBiased L β (fun _ => ENNReal.ofReal S ^ 2 * 1) :=
          Auxiliary265.volumeBiased_mono' fun K =>
            (pow_le_pow_left' (Auxiliary417.nnnorm_le_ofReal (hg K)) 2).trans_eq (mul_one _).symm
      _ = ENNReal.ofReal S ^ 2 := by
          rw [volumeBiased_const_mul hβ (ENNReal.ofReal S ^ 2) (fun _ => 1), volumeBiased_one hβ,
            mul_one]
  have h2 := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hS] at h2

/-- The doubly projected block is homogeneous. -/
theorem both_smul (s : ℝ) (g : Mark) :
    (fun g : Mark => g - markProjection L β θ g) (markedBlock L β (fun _ _ _ _ => 1)
      ((fun g : Mark => g - markProjection L β θ g) (fun K => (s : ℂ) * g K))) =
    fun K => (s : ℂ) * (fun g : Mark => g - markProjection L β θ g) (markedBlock L β
      (fun _ _ _ _ => 1) ((fun g : Mark => g - markProjection L β θ g) g)) K := by
  have hp : ∀ (c : ℂ) (g : Mark), (fun K => c * g K) - markProjection L β θ (fun K => c * g K) =
      fun K => c * (g - markProjection L β θ g) K := by
    intro c g
    funext K
    simp only [Pi.sub_apply, markProjection, inner_const_mul_right]
    ring
  dsimp only
  rw [hp, markedBlock_const_mul, hp]

/-- The gain bound at one intensity: under the operator hypothesis of the target, the pair-weighted
gain sum of the unprojected (`p = false`) or projected (`p = true`) mark `F` of a
square-integrable covariant `f` bounded by `S` is at most `G χ² (‖F‖²/2 + 4 S² c⁻¹ ε)`. -/
theorem gain_instance (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (ha : Auxiliary77.covariant a) {k : Freq} (hf : f ∈ clusterHilbert L β k) {S : ℝ} (hS : 0 ≤ S)
    (hfS : ∀ K, ‖f K‖ ≤ S) (p : Bool) {c : ℝ} (hc : 0 < c)
    (hif : if p then c ≤ phi L β k ∧
        (⨆ g : clusterHilbert L β k,
          ⨆ (_ : volumeBiased L β (fun A => ‖g.1 A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1),
            volumeBiased L β (fun A => ‖(fun g : Mark => g - markProjection L β k g)
              (markedBlock L β (fun _ _ _ _ => 1)
                ((fun g : Mark => g - markProjection L β k g) g.1)) A‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ≤
          1 / 16
      else c = 1 ∧
        (⨆ g : clusterHilbert L β k,
          ⨆ (_ : volumeBiased L β (fun A => ‖g.1 A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1),
            volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) g.1 A‖ₑ ^ 2) ^
              (1 / 2 : ℝ)) ≤ 1 / 16) :
    (∑' q, gain L β a (fun A => (A.1.card : ℂ) *
        (f A.1 - if p then markProjection L β k f A.1 else 0)) q) ≤
      flowG L β * chiReal L β ^ 2 *
        ((nsq L β (fun K => f K - if p then markProjection L β k f K else 0)).toReal / 2 +
          4 * S ^ 2 / c * (boundaryMass L β).toReal) := by
  have hX : 0 ≤ flowG L β * chiReal L β ^ 2 :=
    mul_nonneg (Auxiliary243.flowG_pos hL hβ).le (sq_nonneg _)
  have hε0 : 0 ≤ (boundaryMass L β).toReal := ENNReal.toReal_nonneg
  have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  cases p with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hif
    obtain ⟨rfl, hop⟩ := hif
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    have hB := inner_op_le hβ hf (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (markedBlock L β (fun _ _ _ _ => 1)) (fun s g => markedBlock_const_mul _ _ _)
      (hop.trans_eq h16)
    have hre : (clusterInner L β f (markedBlock L β (fun _ _ _ _ => 1) f)).re ≤
        (nsq L β f).toReal / 16 := (Complex.re_le_norm _).trans (hB.trans_eq (by ring))
    have hg := gain_le hL hβ hf (R := S.toNNReal)
      (fun A _ => (hfS A).trans (Real.le_coe_toNNReal S)) hre
    rw [Real.coe_toNNReal S hS] at hg
    have hf' : (fun K => f K) = f := rfl
    rw [hf', gain_contact hL hβ ha hf hS (fun A => hfS A.1)]
    refine mul_le_mul_of_nonneg_left (hg.trans ?_) hX
    gcongr
    nlinarith [sq_nonneg S]
  | true =>
    simp only [↓reduceIte] at hif
    obtain ⟨hcφ, hop⟩ := hif
    simp only [↓reduceIte]
    have hφ := hc.trans_le hcφ
    have hφ1 : phi L β k ≤ 1 := (phi_bounds hL hβ k).2.1
    have hc1 : c ≤ 1 := hcφ.trans hφ1
    obtain ⟨hFH, hFc, -⟩ := perp_data hβ hf hφ
    set F : Mark := fun A => f A - markProjection L β k f A with hFdef
    have hB := inner_op_le hβ hFH (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (fun g : Mark => (fun g : Mark => g - markProjection L β k g)
        (markedBlock L β (fun _ _ _ _ => 1) ((fun g : Mark => g - markProjection L β k g) g)))
      (fun s g => both_smul s g) (hop.trans_eq h16)
    have hre : (clusterInner L β F (markedBlock L β (fun _ _ _ _ => 1) F)).re ≤
        (nsq L β F).toReal / 16 := by
      rw [← inner_both hL hβ hFH hφ hFc]
      exact (Complex.re_le_norm _).trans (hB.trans_eq (by ring))
    obtain ⟨z, hz, hzn⟩ := projection_data hβ hf hφ
    have hnf := nsq_le_of_bound hβ hS hfS
    have hz2 : ‖z‖ ^ 2 ≤ S ^ 2 / c := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne ENNReal.ofReal_ne_top) hzn
      rw [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hφ.le)] at h
      refine h.trans ?_
      rw [← div_eq_mul_inv]
      exact div_le_div₀ (sq_nonneg _) hnf hc hcφ
    set R : ℝ := S + Real.sqrt (S ^ 2 / c) with hRdef
    have hR0 : 0 ≤ R := by positivity
    have hzR : ‖z‖ ≤ Real.sqrt (S ^ 2 / c) := Real.le_sqrt_of_sq_le hz2
    have hFR : ∀ K, ‖F K‖ ≤ R := by
      intro K
      have e : F K = f K - z * fourierMark k K := by
        simp only [hFdef]
        rw [hz]
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add (hfS K) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_fourierMark_le _ _)).trans hzR
    have hg := gain_le hL hβ hFH (R := R.toNNReal)
      (fun A _ => (hFR A).trans (Real.le_coe_toNNReal R)) hre
    rw [Real.coe_toNNReal R hR0] at hg
    rw [gain_contact hL hβ ha hFH hR0 (fun A => hFR A.1)]
    refine mul_le_mul_of_nonneg_left (hg.trans ?_) hX
    gcongr
    have hs2 : Real.sqrt (S ^ 2 / c) ^ 2 = S ^ 2 / c := Real.sq_sqrt (by positivity)
    have hle : S ^ 2 ≤ S ^ 2 / c := le_div_self (sq_nonneg _) hc hc1
    have h4 : 4 * S ^ 2 / c = 4 * (S ^ 2 / c) := by ring
    rw [hRdef, h4]
    nlinarith [sq_nonneg (S - Real.sqrt (S ^ 2 / c)), hs2, hle]

end GS
end Auxiliary2342
end Z6
