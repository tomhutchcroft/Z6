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
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.StoppedGrowthLowerBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Assembly.PhiBounds
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux4
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8

/-!
# Integrated estimates for a single multiplier

Combines the scalar replacement with the uniform trace bounds for each parity.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

open Auxiliary2974.WideBallTraceWordExpansion

open Auxiliary1208
variable {L m : ℕ} [NeZero m] {β : ℝ≥0}

private noncomputable abbrev extraCost (m : ℕ) (B M P : ℝ) :=
  2*M + transferCost m B M P * 12^6 + 8*24^4*12^6
private noncomputable def totalCost (m : ℕ) (X C H B M P : ℝ) :=
  2*B + (uniformCost m X C H + extraCost m B M P) / continuumC4

private theorem physical_bound {x y : ℝ} {s t : ℂ} {B A U κ d ε : ℝ}
    (hk : 0 < κ) (hd : 0 < d) (hd1 : d ≤ 1) (hB : 0 ≤ B) (hU : 0 ≤ U) (hε : 0 ≤ ε)
    (hp : ‖(x:ℂ) - s / (κ:ℂ)‖ ≤ B*d + B*d^(1/100:ℝ))
    (hy : t / (κ:ℂ) = (y:ℂ))
    (hc : ‖s - t‖ ≤ U*d^(0.000002:ℝ) + A*(ε + d^(0.000002:ℝ))) :
    |x - y| ≤ (2*B + (U + A)/κ)*(ε + d^(0.000002:ℝ)) := by
  have h₁ : d ≤ ε + d^(0.000002:ℝ) := le_add_of_nonneg_of_le hε
    ((Real.rpow_one d).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)))
  have h₂ : d^(1/100:ℝ) ≤ ε + d^(0.000002:ℝ) := le_add_of_nonneg_of_le hε
    (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num))
  rw [← Real.norm_eq_abs, ← Complex.norm_real,Complex.ofReal_sub,← hy]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s / (κ:ℂ)) _).trans ?_
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hk.le,add_mul,
    two_mul,add_mul,div_mul_eq_mul_div,add_mul]
  exact add_le_add (hp.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hB)
    (mul_le_mul_of_nonneg_left h₂ hB))) (div_le_div_of_nonneg_right
      (hc.trans (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε) hU) le_rfl)) hk.le)

private theorem Setup.cost_nonneg {X C H : ℝ} (h : Setup L β m X C H) :
    0 ≤ uniformCost m X C H := by
  have hc : 0 < C := by linarith [h.hC]
  have hh := h.hh
  unfold uniformCost wordCost tailCost
  positivity

private theorem Rows.conclusion (R : Rows m) {X C H M P B ε : ℝ}
    (h : Setup L β m X C H) (hB : 0 < B) (hM : 0 < M) (hP : 0 < P)
    (hid : flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)))
    (hbad : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (hn : Near L β P) (hv : ∀ θ ∈ smallBall L β, MomentEstimate L β θ P)
    (hcap : ∀ θ ∈ smallBall L β, CapEstimate L β θ M)
    (hε : 0 ≤ ε) (p : Profiles m) (hp : R.ProfilesOK p)
    (he₀ : (∫⁻ θ in smallBall L β, ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (2*M*(ε + tol L β)))
    (l : Fin m) (hl : 0 < R.a l) (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≤ vol L β (R.a l) A)
    (hfz : ∀ A (z : Site), f (z +ᵥ A) = f A) (x : ℝ)
    (hc : ‖(x:ℂ) - (∫ θ, cappedTrace L β R.a R.b (fun j => if j = l then f else vol L β (R.a j))
      (fun j => vol L β (R.b j)) R.t θ ∂nuMeasure L β) / (continuumC4 : ℂ)‖ ≤
      B * flowLambda L β + B * flowLambda L β ^ (1/100:ℝ)) :
    |x - ∫ z in {z | ‖z‖ ≤ flowLambda L β ^ (-0.000001:ℝ)}, R.dom L β l p f z ∂omegaMeasure| ≤
      totalCost m X C H B M P * (ε + tol L β) := by
  let e i := if i = l then f else vol L β (R.a i)
  have he i A : e i A ≤ vol L β (R.a i) A := by unfold e;split_ifs with h;exact h ▸ hf A;exact le_rfl
  have he' i A (z : Site) : e i (z +ᵥ A) = e i A := by
    unfold e; split_ifs;exact hfz _ _
    simp [vol,Auxiliary170.volumeMark,normalizedVolume]
  obtain ⟨W,ht,hs,ho,hm⟩ := R.main_eq h.hd e he he'
  have h₄ : 0 < continuumC4 := by unfold continuumC4;positivity
  refine physical_bound h₄ h.hd h.hd1 hB.le h.cost_nonneg hε hc
    (R.shaped_integral h hid l p f) ?_
  rw [← ht]
  let a := transferCost m B M P
  let d := flowLambda L β
  let E θ := ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ +
    ENNReal.ofReal (a * d^(0.00002:ℝ) * major L β θ)
  have hd : 0 < d := h.hd
  have hξ := h.hξ
  have ha : 0 < a := by unfold a transferCost scalarCost;positivity
  have ht₀ : 0 ≤ tol L β := Real.rpow_nonneg hd.le _
  have hx : 0 < extraCost m B M P := by change 0 < 2*M + a*12^6 + _;positivity
  refine W.comparison h _ hs ho _ (R.shaped_integrable h.hb hn l p hp f hf) E
    (extraCost m B M P * (ε + tol L β)) (by positivity) ?_ ?_
  · intro θ hθ
    rw [hm,← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (R.transfer h hB hM hP hbad θ hθ hn (hv θ hθ) (hcap θ hθ)
      p hp l hl f hf)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (by change 0 ≤ a*d^(0.00002:ℝ)*major L β θ;unfold major Auxiliary344.profile;positivity),ofReal_norm]
  have meas := (Auxiliary344.continuous_profile (corrLength L β) (-5) h.hξ.le).measurable
  unfold E
  erw [lintegral_add_right _ ((meas.const_mul (a * d^(0.00002:ℝ))).ennreal_ofReal)]
  refine (add_le_add he₀ (major_bound h.hξ (by positivity : 0 ≤ a*d^(0.00002:ℝ)) _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (2*M + a*12^6 + 8*24^4*12^6) * _
  rw [add_mul,add_mul, mul_right_comm a]
  exact le_add_of_le_of_nonneg (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_of_le hε (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)))
      (by positivity))) (by positivity)

private theorem rayleigh_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (hs : |(∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re / phi L β θ ^ 2 - 1| ≤ 1) :
    ‖markRayleigh L β θ‖ₑ ^ 2 ≤ 4 := by
  let s := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re
  have hp := phi_bounds hL hb θ
  have hφ := hp.2.2.1.trans_le hp.2.2.2
  have hu : |s / phi L β θ ^ 2| ≤ 2 := by
    have := abs_le.mp hs
    exact abs_le.mpr ⟨by unfold s;linarith,by unfold s;linarith⟩
  have he : markRayleigh L β θ = (s / phi L β θ ^ 2 : ℝ) * (phi L β θ:ℂ) := by
    push_cast
    rw [show (s:ℂ) = _ from (Auxiliary140.sigma_pairing hL hb θ).2]
    change _ / (phi L β θ:ℂ) = _
    field_simp
    rfl
  rw [he,← ofReal_norm,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg hφ.le]
  exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right (abs_nonneg _) hp.2.1).trans hu)) 2).trans_eq (by norm_num)

private theorem stopped_controls {P : ℝ} (hL : 1 ≤ L) (hb₀ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    (hd1 : flowLambda L β ≤ 1) (hP : 0 < P)
    (hsmall : P * flowLambda L β ^ (0.00002:ℝ) ≤ 1)
    (prof :
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ Φ β < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| +
       |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
       |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ P * d ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ P * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (P * d ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
    (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ P * d ^ (2 / 100000 : ℝ)) ∧
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ P * d ^ (1 / 4000000 : ℝ)) :
    Near L β P ∧ (∀ θ ∈ smallBall L β, MomentEstimate L β θ P) ∧
    (∀ θ ∈ smallBall L β, ‖markRayleigh L β θ‖ₑ ^ 2 ≤ 4) ∧
    (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal (continuumC4 * (1+P)) := by
  have hz θ (hθ : θ ∈ smallBall L β) := prof.1 θ (by
    have he : torusFreqNorm θ * corrLength L β ≤ 2 * flowLambda L β ^ (-0.000001:ℝ) :=
      le_trans hθ (le_mul_of_one_le_left (by positivity) (by norm_num))
    convert he using 1;norm_num)
  have hs θ (hθ : θ ∈ smallBall L β) := (hz θ hθ).2.2.2.2.1.trans
    (show P * flowLambda L β ^ (2/100000:ℝ) ≤ 1 by convert hsmall using 1;norm_num)
  refine ⟨fun θ hθ => ⟨?_,(hz θ hθ).2.2.2.2.2.2⟩,?_,?_,?_⟩
  · refine le_trans ?_ (hs θ hθ)
    repeat' first | exact le_rfl | refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  · intro θ hθ
    unfold MomentEstimate
    rw [show (0.00002:ℝ) = 2/100000 by norm_num]
    exact (hz θ hθ).2.2.2.2.2.1
  · intro θ hθ
    apply rayleigh_estimate hL hb
    refine le_trans ?_ (hs θ hθ)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    simp only [Real.toNNReal_coe]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · apply stopped_phi_energy hL hb₀ hb hd
    have hu := (abs_le.mp prof.2.2.2).2.trans (mul_le_of_le_one_right hP.le
      (Real.rpow_le_one hd.le hd1 (by norm_num)))
    exact (sub_le_iff_le_add.mp hu).trans_eq (add_comm ..)

private theorem WordData.single_integrated (W : WordData L β m) {X C H B M P : ℝ}
    (h : Setup L β m X C H) (hB : 0 < B) (hM : 0 < M) (hP : 0 < P) (hn : Near L β P)
    (hr : ∀ θ ∈ smallBall L β, ‖markRayleigh L β θ‖ₑ ^ 2 ≤ 4)
    (l : Fin m) (f : Finset Site → ℝ≥0∞)
    (hf : ∀ A, f A ≤ 1)
    (ho : ∀ i, i ≠ l → i ∈ W.S) (hz : ∀ i, W.a i = 0)
    (hplain : ∀ i, (∀ A, W.o i A ≤ vol L β (W.b i) A) ∧ ∀ n, W.t i n = 1)
    (hcase : (l ∈ W.S ∧ ∀ A, W.e l A = ((f A.1).toReal:ℂ)) ∨ (l ∉ W.S ∧ W.o l = f))
    (x : ℝ≥0∞) (hx : x < ⊤)
    (hc : ‖(x.toReal:ℂ) - (∫ θ, W.trace θ ∂nuMeasure L β) / (continuumC4:ℂ)‖ ≤
      B * flowLambda L β + B * flowLambda L β ^ (1/100:ℝ))
    {D : ℝ} (hD : 0 ≤ D) (hcost : totalCost m X C H B M P ≤ D) :
    x ≤ ENNReal.ofReal D * ((∑' A : Shape, prob L β A * f A.val) + ENNReal.ofReal (tol L β)) := by
  let E := ∑' A : Shape, prob L β A * f A.val
  have hE : E ≠ ⊤ := (scalar_fweight_finite h.hb 0 f (by simpa using hf)).ne
  have ht : 0 ≤ tol L β := Real.rpow_nonneg h.hd.le _
  have h₄ : 0 < continuumC4 := by unfold continuumC4;positivity
  have hbnd θ (hθ : θ ∈ smallBall L β) :
      ‖W.main θ Finset.univ - (0:ℂ)‖ₑ ≤ ENNReal.ofReal (8*24^4 * major L β θ) * E := by
    rw [sub_zero]
    apply W.single h.hb h.hξ θ l f ho hz _ (hn.inv_le θ hθ)
    rcases hcase with ⟨hl,he⟩ | ⟨hl,he⟩
    · rw [WordData.coeff,ite_eq_left hl,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      refine mul_le_mul' ((ENNReal.ofReal_le_one.mpr (psi_le ..)).trans (by norm_num)) ?_
      refine tsum_le_tsum fun A => mul_le_mul_left (mul_le_mul_right ?_ _) _
      rw [he,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    · refine (mul_le_of_le_one_right' (W.score_one h.hb θ l (hz l))).trans ?_
      rw [WordData.coeff,ite_eq_right hl,eNorm_mul,eNorm_pow,he]
      exact mul_le_mul' (hr θ hθ) (bracket_bound h.hb θ f)
  have ha : 8*24^4*12^6 ≤ extraCost m B M P := le_add_of_nonneg_left
    (by unfold transferCost scalarCost;positivity)
  have ha' : 0 < extraCost m B M P := lt_of_lt_of_le (by positivity) ha
  have hi : (∫⁻ θ in smallBall L β, ENNReal.ofReal (8*24^4 * major L β θ) * E ∂nuMeasure L β) ≤
      ENNReal.ofReal (extraCost m B M P * (E.toReal + tol L β)) := by
    rw [lintegral_mul_const' _ _ hE]
    refine (mul_le_mul_left (major_bound h.hξ (by positivity : (0:ℝ) ≤ 8*24^4) _) E).trans ?_
    rw [ENNReal.ofReal_mul ha'.le,ENNReal.ofReal_add ENNReal.toReal_nonneg ht,ENNReal.ofReal_toReal hE]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ha) le_self_add
  have hc' := W.comparison h Finset.univ (Finset.subset_univ _) (fun i _ _ => hplain i)
    (fun _ => 0) (by simp) _ _ (by positivity) hbnd hi
  rw [integral_zero] at hc'
  have hy := physical_bound h₄ h.hd h.hd1 hB.le h.cost_nonneg (show 0 ≤ E.toReal from ENNReal.toReal_nonneg) hc
    (show (0:ℂ) / (continuumC4:ℂ) = ((0:ℝ):ℂ) by simp) hc'
  rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hy
  have hu := hy.trans (mul_le_mul_of_nonneg_right hcost (add_nonneg ENNReal.toReal_nonneg ht))
  have hu' := ENNReal.ofReal_le_ofReal hu
  rwa [ENNReal.ofReal_toReal hx.ne, ENNReal.ofReal_mul hD,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ht, ENNReal.ofReal_toReal hE] at hu'

private theorem single_site {X C H B M P : ℝ}
    (h : Setup L β m X C H) (hB : 0 < B) (hM : 0 < M) (hP : 0 < P) (hn : Near L β P)
    (hr : ∀ θ ∈ smallBall L β, ‖markRayleigh L β θ‖ₑ ^ 2 ≤ 4) (hm : 1408 ≤ 2*m)
    (l : Fin m) (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≤ 1)
    {D : ℝ} (hD : 0 ≤ D) (hcost : totalCost m X C H B M P ≤ D)
    (e o : Fin m → Finset Site → ℝ≥0∞) (J : Finset (Fin m)) (hj : J ⊆ {l})
    (he : ∀ i A, e i A ≤ vol L β 0 A) (ho : ∀ i A, o i A ≤ vol L β 0 A)
    (hez : ∀ i A (z : Site), e i (z +ᵥ A) = e i A) (hoz : ∀ i A (z : Site), o i (z +ᵥ A) = o i A)
    (hs : ∀ i ∉ J, ∀ A, o i A = 1)
    (hcase : (l ∉ J ∧ e l = f) ∨ (l ∈ J ∧ o l = f))
    (x : ℝ≥0∞)
    (hc : x < ⊤ ∧ ‖(x.toReal:ℂ) - (∫ θ, cappedTrace L β (fun _ => 0) (fun _ => 0)
      e o (fun _ _ => 1) θ ∂nuMeasure L β) / (continuumC4:ℂ)‖ ≤
      B * flowLambda L β + B * flowLambda L β ^ (1/100:ℝ)) :
    x ≤ ENNReal.ofReal D * ((∑' A : Shape, prob L β A * f A.val) + ENNReal.ofReal (tol L β)) := by
  have hj' : J.card ≤ 3 := (Finset.card_le_card hj).trans (by simp)
  let W := mkWord h.hd (fun _ => 0) (fun _ => 0) J e o (fun _ _ => 1)
    (by simpa using hm) hj' (by simp) he ho (by simp) (by simp) (fun i _ => hs i) hez hoz
  have hS (i : Fin m) : i ∈ W.S ↔ i ∉ J := by
    change i ∈ Finset.univ.filter (fun j => 0 = (0:ℕ) ∧ j ∉ J) ↔ _
    simp
  have hu i : W.o i = o i := by
    change capped L β 0 (o i) = o i
    funext A; simp [capped]
  refine W.single_integrated h hB hM hP hn hr l f hf ?_ (fun _ => rfl) ?_ ?_ x hc.1 hc.2 hD hcost
  · exact fun i hi => (hS i).mpr fun hu => hi (Finset.mem_singleton.mp (hj hu))
  · intro i
    rw [hu]
    exact ⟨ho i, fun _ => rfl⟩
  rcases hcase with ⟨hl,hf⟩ | ⟨hl,hf⟩
  · refine Or.inl ⟨(hS l).mpr hl,fun A => ?_⟩
    change ((capped L β 0 (e l) A.val).toReal : ℂ) = _
    simp [hf,capped]
  exact Or.inr ⟨fun hh => (hS l).mp hh hl,(hu l).trans hf⟩

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
