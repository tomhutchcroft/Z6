module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec7
public import Z6.External.Russo
import all Z6.Proofs.StoppedSpatialClockTransportEquationsAux
import all Z6.Proofs.StoppedSpatialClockMassEquationAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.NormalizedScalarPathDeficitEquations
import all Z6.Common.FlowRatesContinuous
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.ClockConstantBLastUnitImprovementAux

/-! # Transport of the stopped spatial clock -/

public section
open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace
namespace Z6

namespace Auxiliary782

open Auxiliary783 Laplacian Set
variable {L : ℕ} {β : ℝ≥0}

private theorem ratio_deriv (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < flowG L β * chiReal L β) (z : ℝ) :
    HasDerivAt (fun b : ℝ => 1 - z / clockScale L b.toNNReal)
      (z / clockScale L β * (flowG L β * chiReal L β * (1 + gRate L β) +
        switchingFactor L β + entryJ L)) (β : ℝ) := by
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hw : (β : ℝ) ∈ Auxiliary929.subcriticalWindow L := ⟨hx,hc⟩
  have hχ := chiReal_pos hc
  let G := fun b => flowG L b * chiReal L b
  have hG : Auxiliary564.RateAt β (flowG L) (G β * gRate L β) :=
    Auxiliary564.from_log hx hc hg (Auxiliary929.analytic_flowG L _ hw).differentiableAt (Auxiliary929.flowG_pos_real hL hw)
  have hX : Auxiliary564.RateAt β (chiReal L) (G β) := by
    unfold Auxiliary564.RateAt G
    rw [flowG_eq_deriv L hx]
    convert (Auxiliary755.differentiableAt_chiReal hx hc).hasDerivAt using 1
    field_simp
  have hd : HasDerivAt G ((G β * gRate L β + G β) * G β) (β : ℝ) := Auxiliary564.RateAt.mul hG hX
  have hJ := entryJ_pos hL
  have hp : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hx hJ))
  have he := (((hasDerivAt_id' (β : ℝ)).mul_const (entryJ L)).exp.sub_const 1)
  have ha := (hasDerivAt_const (β : ℝ) (entryJ L)).div he hp.ne'
  have hs := (((ha.div hd hg.ne').const_mul z).const_sub 1)
  refine HasDerivAt.congr_of_eventuallyEq (f := fun b : ℝ =>
    1 - z * ((entryJ L / (Real.exp (b * entryJ L) - 1)) / G b)) ?_ ?_
  · convert hs using 1
    change z / (G β / (entryJ L / (Real.exp ((β:ℝ) * entryJ L) - 1))) * _ = _
    unfold switchingFactor
    change 0 < G β at hg
    simp only [Pi.div_apply]
    change z / (G β / _) * (G β * _ + _ + _) = _
    generalize Real.exp ((β:ℝ) * entryJ L) = e at hp ⊢
    field_simp [hp.ne']
    ring
  filter_upwards [lt_mem_nhds hx] with b h
  simp only [clockScale,switchingFactor,Real.coe_toNNReal _ h.le,G,div_eq_mul_inv, mul_inv_rev, inv_inv]

-- The switching term cancels the matching contribution to the derivative
-- of the test parameter, leaving the rate g and the entry factor j / G.
private theorem algebra {g u dl j n a G U s z H S R t d w w₀ : ℝ}
    (hn : 0 < n) (hg : 0 < G) (hu : 0 < U) (hs : 0 < s) (hz : 0 < z) (han : a * n = G)
    (ht : t + (1 + (1+1)*g + dl + 1 + u) * (w / (U*s)) =
      (2*G * (w + s*(1+u)*(H*U)) +
        a * ((1-z/n)*d + 2 / (1-(1-z/n)) * (w₀-w)) - G*U*S - R +
        z/n * (G*(1+g)+a+j)*d - 2*G*w) / (G*(U*s))) :
    t + (1+z)*((-1/n)*d/(U*s)) + 2*(w/(U*s)) =
      2*(w₀/(U*s) - w/(U*s))/z + 2*H + -S/s +
      (2*u*H - (2*g+dl+u)*(w/(U*s)) + (g+j/G)*(z/n*d/(U*s)) - R/(G*U*s)) := by
  rw [sub_sub_cancel] at ht
  rw [(eq_div_iff hn.ne').mpr han] at ht
  rw [eq_sub_of_add_eq ht]
  field_simp
  ring

private theorem test_range {z n : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2)) (hn : 1 ≤ n) :
    1-z/n ∈ Ioo (0:ℝ) 1 := by
  have hp := zero_lt_one.trans_le hn
  exact ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith [hz.2])),sub_lt_self _ (div_pos hz.1 hp)⟩

private theorem test_cast (n z : ℝ) :
    clockTest n (z : ℂ) = fun j => ((clockTest n z j : ℝ) : ℂ) := by
  funext j
  simp [clockTest]

-- Normalize by the spatial unit. The witness m equals minus z times
-- the z derivative and is bounded by the mass at zero.
private theorem normalize (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < flowG L β * chiReal L β)
    (hu : 0 < cycleUnitU L β 2) (hs : 0 < xiSqReal L β) (ha : 0 < switchingFactor L β)
    (hn : 1 ≤ clockScale L β) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2)) {R : E → ℂ} {y : ℝ}
    (hd : HasDerivAt (fun b : ℝ => clockLabelledH L b.toNNReal f
      (clockTest (clockScale L β) z)) y (β : ℝ))
    (he : let φ := clockTest (clockScale L β) z
          y = 2 * (flowG L β * chiReal L β) *
            (clockLabelledH L β f φ + xiSqReal L β * (1 + uRate L β) *
              (clockHTransform L β z * cycleUnitU L β 2)) +
            switchingFactor L β * clockLabelledH L β f (clockGeneratorTest φ) -
            cycleUnitU L β 3 * (laplacian (clockPhasedSource L β (fun n => φ n)) 0).re -
            (laplacian R 0).re) :
    let σ (b w : ℝ) := clockSigma L b.toNNReal w
    let G := flowG L β * chiReal L β
    let g := gRate L β
    let u := uRate L β
    let H := clockHTransform L β z
    let dl := timeDeriv L (flowLambda L) β / flowLambda L β
    DifferentiableAt ℝ (fun b => σ b z) (β:ℝ) ∧ DifferentiableAt ℝ (σ β) z ∧
    ∃ m : ℝ, |m| ≤ clockSigma L β (0:ℝ) ∧
      timeDeriv L (fun b => σ b z) β + (1+z)*deriv (σ β) z + 2*σ β z =
        2*(σ β 0 - σ β z)/z + 2*H +
        (clockSpatialSource L β (clockTest (clockScale L β) (z:ℂ))).re +
        (2*u*H - (2*g+dl+u)*σ β z + (g+entryJ L/G)*m -
          (laplacian R 0).re/(G*cycleUnitU L β 2*xiSqReal L β)) := by
  intro σ G g u H dl
  let n := clockScale L β
  let q := 1 - z/n
  let W := clockLabelledH L β f
  let d := W (dd q q)
  let U := cycleUnitU L β 2 * xiSqReal L β
  have hq : q ∈ Ioo (0:ℝ) 1 := test_range hz hn
  have hU : 0 < U := mul_pos hu hs
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hc : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  -- Vary the intensity at fixed z, then vary z at fixed intensity.
  have hr := ratio_deriv hL hb hx hg z
  have ht := moving hL hb hx (b := id) (x := (β:ℝ)) (r := fun b : ℝ => 1 - z / clockScale L b.toNNReal) rfl continuousAt_id hq
    (by simp [q,n]) hr hd
  have hp : 0 < cycleUnitU L (β:ℝ).toNNReal 2 * xiSqReal L (β:ℝ).toNNReal := by
    simpa using hU
  obtain ⟨h₁,h₂⟩ := Auxiliary564.divide hx hc hg (Auxiliary565.spatial_unit hL hb hx hg 1) hp ht
  have hv : HasDerivAt (fun w : ℝ => 1 - w / n) (-1/n) z := by
    simpa only [neg_div] using ((hasDerivAt_id' z).div_const n).const_sub 1
  have hz' := moving hL hb hx (x := z) (r := fun w => 1-w/n) (b := fun _ => (β:ℝ)) rfl continuousAt_const hq rfl hv
    (hasDerivAt_const z _)
  have hdz : HasDerivAt (σ β) ((-1/n)*d/U) z := by
    rw [show σ β = fun w : ℝ => clockSigma L β w by simp [σ]]
    simpa only [Real.toNNReal_coe, zero_add] using! hz'.div_const U
  obtain ⟨hd₀,hd₁,hgen⟩ := sum_test hL hb hx hq
  have hzero : clockTest n (0:ℝ) = fun _ => 1 := by funext j; simp [clockTest]
  refine ⟨h₁,hdz.differentiableAt,z/n*d/U,?_,?_⟩
  · have hq₀ : 1-q = z/n := sub_sub_cancel ..
    have hp' := div_pos hz.1 hn'
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hp'.le hd₀) hU.le)]
    change _ ≤ W (clockTest n (0:ℝ)) / U
    rw [hzero]
    apply div_le_div_of_nonneg_right _ hU.le
    rw [hq₀,← div_eq_mul_inv] at hd₁
    rw [mul_comm]; exact (le_div_iff₀ hp').mp hd₁
  change y = 2 * G * (W (fun i => q^i) + xiSqReal L β * (1+u) *
    (H * cycleUnitU L β 2)) + switchingFactor L β * W (clockGeneratorTest (fun i => q^i)) -
    cycleUnitU L β 3 * _ - _ at he
  rw [cycleUnitU_succ L β 2] at he
  unfold W at he
  rw [hgen] at he
  rw [hdz.deriv, test_cast, clockSpatialSource, Complex.div_ofReal_re, Complex.neg_re]
  have he₀ : σ β 0 = W (fun _ => 1) / U := by
    simp only [σ, Real.toNNReal_coe]
    change W (clockTest n (0:ℝ)) / U = _
    rw [hzero]
  rw [he₀]
  have han : switchingFactor L β * n = G := by
    unfold n clockScale G; field_simp
  simp only [Nat.cast_one, id_eq, Real.toNNReal_coe, he] at h₂
  rw [show σ β z = clockSigma L β z by simp [σ]]
  exact algebra hn' hg hu hs hz.1 han h₂

-- The rate terms are linear in the coupling, so the exponent can be
-- capped at two before the factor of one half from curvature.
private theorem err {u g v l dl j H s m r M A B D p : ℝ} (hM : 0 < M) (hA : 0 < A)
    (hD : 0 < D) (hl : 0 < l) (hlp : l ≤ l^p)
    (hrate : |g| + |v| + |u| ≤ A*l)
    (hd : 10*l^2 ≤ -dl) (hd' : -dl ≤ A*l^2)
    (hj : |j| ≤ D*l) (hH : |H| ≤ M) (hs : |s| ≤ M) (hm : |m| ≤ M)
    (hr : |r| ≤ B*l^p) :
    |2*u*H - (2*g+dl/l+u)*s + (g+j)*m - r| ≤ (B + (7*A+D)*M)*l^p := by
  have hg : |g| ≤ A*l := by linarith only [hrate,abs_nonneg v,abs_nonneg u]
  have hu : |u| ≤ A*l := by linarith only [hrate,abs_nonneg v,abs_nonneg g]
  have hd₁ : |dl/l| ≤ A*l := by
    rw [abs_div,abs_of_pos hl,abs_of_nonpos (by linarith only [hd,sq_nonneg l] : dl ≤ 0)]
    exact (div_le_iff₀ hl).mpr (by linarith only [hd'])
  have hc : |2*g+dl/l+u| ≤ 4*A*l := by
    refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hg,hd₁,hu]
  have h₁ : |2*u*H| ≤ 2*(A*l)*M := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  have h₂ : |(2*g+dl/l+u)*s| ≤ 4*A*l*M := by rw [abs_mul]; gcongr
  have h₃ : |(g+j)*m| ≤ (A*l+D*l)*M := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le ..).trans (add_le_add hg hj)) hm (abs_nonneg _) (by positivity)
  refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂)) h₃)) hr) |>.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hlp (show 0 ≤ (7*A+D)*M by positivity)]

private theorem hbound {M z : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2)) (hn : 1 ≤ clockScale L β)
    (hσ : clockSigma L β (0:ℝ) ≤ M) (hx : |clockX L β (0:ℝ)| ≤ M)
    (hi : Integrable (clockTest (clockScale L β) z) (clockH L β))
    (hj : Integrable (clockTest (clockScale L β) (0:ℝ)) (clockH L β)) :
    |clockHTransform L β z| ≤ M := by
  have hq := test_range hz hn
  have hφ (n : ℕ) : clockTest (clockScale L β) z n ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hq.1.le n,pow_le_one₀ hq.1.le hq.2.le⟩
  rw [abs_of_nonneg (show 0 ≤ clockHTransform L β z from integral_nonneg fun n => (hφ n).1)]
  have hh : clockHTransform L β z ≤ clockHTransform L β (0:ℝ) :=
    integral_mono hi hj fun n => (hφ n).2.trans_eq (by simp [clockTest])
  rw [clockX,abs_le] at hx
  linarith only [hh,hx.1,hσ]

private theorem inv_scale {D : ℝ} (hL : 1 ≤ L) (hn : 1 ≤ clockScale L β)
    (hi : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ D)
    (hg : 0 < flowG L β * chiReal L β) :
    |entryJ L / (flowG L β * chiReal L β)| ≤ D := by
  rw [abs_of_pos (div_pos (entryJ_pos hL) hg), entryJ, div_eq_mul_inv, ← mul_inv, ← mul_assoc]
  exact (le_add_of_nonneg_left (inv_nonneg.mpr (zero_le_one.trans hn))).trans hi

private theorem subtract (L : ℕ) {x z : ℝ} (hx : 0 < x) (σ H : ℝ → ℝ → ℝ)
    (hs : DifferentiableAt ℝ (fun b => σ b z) x) (hs' : DifferentiableAt ℝ (σ x) z)
    (hh : DifferentiableAt ℝ (fun b => H b z) x) (hh' : DifferentiableAt ℝ (H x) z)
    (spatial scalar r : ℝ) :
    let X (b w : ℝ) := σ b w - 2*H b w
    let tr (F : ℝ → ℝ → ℝ) := timeDeriv L (fun b => F b z) x + (1+z)*deriv (F x) z
    tr σ + 2*σ x z = 2*(σ x 0-σ x z)/z + 2*H x z + spatial + r →
    (∀ F ∈ ([σ,H,X] : List (ℝ → ℝ → ℝ)),
      DifferentiableWithinAt ℝ (fun b => F b z) (Set.Ici 0) x ∧ DifferentiableAt ℝ (F x) z) ∧
    tr X + 2*X x z = 2*(X x 0-X x z)/z + spatial - 2*scalar + r -
      2*(tr H + H x z - 2*(H x 0-H x z)/z - scalar) := by
  intro X tr he
  constructor
  · intro F hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨hs.differentiableWithinAt,hs'⟩
    · exact ⟨hh.differentiableWithinAt,hh'⟩
    · exact ⟨(hs.sub (hh.const_mul 2)).differentiableWithinAt, hs'.sub (hh'.const_mul 2)⟩
  have ht : tr X = tr σ - 2*tr H := by
    simp only [tr,X,timeDeriv,derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    rw [deriv_fun_sub hs (hh.const_mul 2), deriv_const_mul _ hh,
      deriv_fun_sub hs' (hh'.const_mul 2), deriv_const_mul _ hh']
    ring
  rw [ht]
  unfold X
  linear_combination he

private theorem rem_bound {L : ℕ} {β : ℝ≥0} {B c : ℝ} {R : Auxiliary783.E → ℂ}
    (hB : 0 < B) (hl : 0 < flowLambda L β) (hl' : flowLambda L β ≤ 1)
    (hU : 0 < flowG L β * chiReal L β * cycleUnitU L β 2)
    (hs : 0 < xiSqReal L β)
    (hR : ‖Laplacian.laplacian R 0‖ ≤ B * flowLambda L β ^ (c / 2) *
      (flowG L β * chiReal L β * cycleUnitU L β 2) * corrLength L β ^ 2) :
    |(Laplacian.laplacian R 0).re / (flowG L β * chiReal L β * cycleUnitU L β 2 * xiSqReal L β)| ≤
      B * flowLambda L β ^ (min c 2 / 2) := by
  rw [corrLength_sq, mul_assoc (B * _) _ _] at hR
  rw [abs_div,abs_of_pos (mul_pos hU hs),div_le_iff₀ (mul_pos hU hs)]
  exact ((Complex.abs_re_le_norm _).trans hR).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl' (by gcongr; exact min_le_left ..))
      hB.le) (mul_pos hU hs).le)
end Auxiliary782

open Auxiliary782 Auxiliary783

set_option linter.unusedVariables false in
/-- The labelled generator and remainder give the tested curvature identity with a small error. The
mass and scale bounds control its other errors. Scalar transport supplies differentiability of H.
Continuation provides the histories in the application, already included here in the standing
assumptions. -/
theorem stopped_spatial_clock_transport_equations_of_inputs_v3
    (h_labelled_clock_generator_and_exact_remainder : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)),
    let θ := F19.rescaledTorusFrequency 1 k
    let e : (Fin 6 → ℤ) → ℂ := fun z => mFourier z θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let U₃ := cycleUnitU L β 3
    let a := switchingFactor L β
    ∃ hθ : torusFreqNorm θ * corrLength L β ≤ 1,
      0 < chiReal L β * phi L β θ ∧ 0 < a ∧ 0 < U₃ ∧
      (∀ z, e z = Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ))) ∧
      DifferentiableWithinAt ℝ logTau (Set.Ici 0) β ∧
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        (Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
            (Fin 6 → ℤ) × (Fin 6 → ℤ) => e (p.2.2.2 - p.2.2.1) * ψ p.2.1)
          (clockLabelledMeasure L β)) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β e ψ) ∧
      Integrable (fun p : ℕ × ℕ × (Fin 6 → ℤ) =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β) ∧
      let Λ := (logTwoPointFourierDeriv L β θ hθ : ℂ)
      ∃ R : ℂ,
        HasDerivWithinAt μ
          ((2 : ℂ) * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ)
    (h_labelled_clock_remainder_bounds : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (J : ℕ), ∃ C > (0 : ℝ), ∃ Cder : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → j ≤ J → 0 < Cder j) ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ‖f k‖ ≤ C * lam ^ c * unit) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ J →
            ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
              ContDiffAt ℝ (2 * j : ℕ) f k ∧
              ∀ i : Fin 6, ‖iteratedDeriv (2 * j)
                (fun a : ℝ => f (k + a • EuclideanSpace.single i (1 : ℝ))) 0‖ ≤
                Cder j * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) * unit) ∧
          ContDiffAt ℝ 2 f 0 ∧
          ‖Laplacian.laplacian f 0‖ ≤ C * lam ^ (c / 2) * unit * ξ ^ 2)
    (h_stopped_spatial_clock_masses_and_transform_bounds : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let sig₀ := clockSigma L β (0 : ℝ)
        let H₀ := clockHTransform L β (0 : ℝ)
        let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
        0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧ 1 ≤ clockScale L β ∧
        0 ≤ sig₀ ∧ sig₀ ≤ C ∧ |clockX L β (0 : ℝ)| ≤ C ∧
        (∀ z ∈ Set.Icc (0 : ℝ) (clockScale L β),
          Integrable (clockTest (clockScale L β) z) (clockH L β) ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 * clockTest (clockScale L β) z p.2.1)
            (clockLabelledMeasure L β) ∧
          |clockSigma L β z| ≤ sig₀ ∧ |clockX L β z| ≤ sig₀ + 2 * H₀) ∧
        (∀ z ∈ D,
          Integrable (clockTest (clockScale L β) z) (clockH L β) ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            ((‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 : ℝ) : ℂ) *
              clockTest (clockScale L β) z p.2.1) (clockLabelledMeasure L β) ∧
          ‖clockSigma L β z‖ ≤ sig₀ ∧ ‖clockX L β z‖ ≤ sig₀ + 2 * H₀))
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_clock_stopped_scalar_transport : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
          let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
          let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
          let ez := clockTest (clockScale L β) z
          let lam := flowLambda L β
          DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
          DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
          Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
          Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
          Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
          ∃ ρ₁ ρ₂ : ℝ,
            timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
              2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
            timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
              2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
            |ρ₁| ≤ C * (lam ^ c + lam * H β 0) ∧
            |ρ₂| ≤ C * (lam ^ c + lam * (H β 0 + M β 0)))
    (h_continuation_supplies_spatial_transport_windows : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
    (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k),
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ),
    1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs))
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let sig (b : ℝ) (z : ℝ) := clockSigma L b.toNNReal z
        let H (b : ℝ) (z : ℝ) := clockHTransform L b.toNNReal z
        let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
        let lam := flowLambda L β
        0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < cycleUnitU L β 2 ∧
        0 < xiSqReal L β ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
          let ez := clockTest (clockScale L β) z
          let ezC := clockTest (clockScale L β) (z : ℂ)
          let spatial := (clockSpatialSource L β ezC).re
          let scalar := clockCycleSource L β ez
          let transport (F : ℝ → ℝ → ℝ) :=
            timeDeriv L (fun b => F b z) β + (1 + z) * deriv (F β) z
          (∀ w ∈ ({0, z} : Set ℝ),
            Integrable (clockTest (clockScale L β) w) (clockH L β) ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 * clockTest (clockScale L β) w p.2.1)
              (clockLabelledMeasure L β)) ∧
          Integrable (fun p : ℕ × ℕ × Site =>
            (1 + ‖latticeEuclid p.2.2‖ ^ 2) * ez p.1) (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β ezC) 0 ∧
          (∀ F ∈ ([sig, H, X] : List (ℝ → ℝ → ℝ)),
            DifferentiableWithinAt ℝ (fun b => F b z) (Set.Ici 0) β ∧
            DifferentiableAt ℝ (F β) z) ∧
          let ρ₁ := transport H + H β z - 2 * (H β 0 - H β z) / z - scalar
          ∃ ρ₃ : ℝ, |ρ₃| ≤ C * lam ^ (c / 2) ∧
            transport sig + 2 * sig β z = 2 * (sig β 0 - sig β z) / z + 2 * H β z + spatial + ρ₃ ∧
            transport X + 2 * X β z = 2 * (X β 0 - X β z) / z + spatial - 2 * scalar + ρ₃ - 2 * ρ₁ := by
  intro M_B
  obtain ⟨c,hc,τ₁,hτ₁,hrem⟩ := h_labelled_clock_remainder_bounds Cb CopAbs δ c₀ Ce K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τ₂,hτ₂,hmass⟩ := h_stopped_spatial_clock_masses_and_transform_bounds
    Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨_,_,τ₃,hτ₃,hscalar⟩ := h_clock_stopped_scalar_transport Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨A,_,hA,_,hscale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨D,hD,L₁,hscale⟩ := hscale 1
  obtain ⟨L₂,hray⟩ := rayleigh_data δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  have hlim : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp Auxiliary521.tendsto_entryJ).1.const_mul c₀⁻¹
  obtain ⟨L₃,hsml⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨min c 2,lt_min hc two_pos,min τ₁ (min τ₂ τ₃),lt_min hτ₁ (lt_min hτ₂ hτ₃),?_⟩
  intro τe hτ hτ' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨ht₁,h23⟩ := le_min_iff.mp hτ'
  obtain ⟨ht₂,ht₃⟩ := le_min_iff.mp h23
  obtain ⟨B,hB,_,_,L₄,hL₄,hrem⟩ := hrem τe hτ ht₁ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst 1
  obtain ⟨M,hM,L₅,_,hmass⟩ := hmass τe hτ ht₂ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_,_,L₆,hscalar⟩ := hscalar τe hτ ht₃ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨B+(7*A+D)*M,by positivity,max (max L₁ (max L₂ L₃)) (max L₄ (max L₅ L₆)),
    hL₄.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro L hL T hSt hstop hvar hloss β hb hs ht sig H X lam
  simp only [ge_iff_le,max_le_iff] at hL
  obtain ⟨⟨hl₁,hl₂,hl₃⟩,hl₄,hl₅,hl₆⟩ := hL
  have hL1 : 1 ≤ L := hL₄.trans hl₄
  have ht' : flowTime L β ≤ T := ht.trans (sub_le_self _ zero_le_one)
  have hcrit : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  obtain ⟨hx',hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 hSt.1 hb hs ht'
  have hx : 0 < (β:ℝ) := lt_of_lt_of_le (by norm_num) hx'
  have hl₁' : lam ≤ 1 := hlam.trans (hsml L hl₃).le
  have hG := Auxiliary243.flowG_pos hL1 hb
  have hχ := chiReal_pos hcrit
  have hg := mul_pos hG hχ
  obtain ⟨_,_,_,_,hl,_,_,hrate,hd,hd',_,hi⟩ := hscale L hl₁ T hSt.1 hstop β hb hs ht'
  obtain ⟨hlog,hax,hsum⟩ := hray L hl₂ T hSt.1 β hb hs ht'
  obtain ⟨hu,hξ,hn,_,hσ,hX,hm,_⟩ := hmass L hl₅ T hSt hstop hvar hloss β hb hs ht
  refine ⟨hG,hχ,hu,hξ,hl,hn,(Auxiliary755.differentiableAt_flowTime hx hcrit).differentiableWithinAt,
    by rw [derivWithin_flowTime hx.le hcrit]; exact hg,?_⟩
  intro z hz ez ezC spatial scalar transport
  have hq := test_range hz hn
  have hz' : z ∈ Set.Icc (0:ℝ) (clockScale L β) := ⟨hz.1.le,hz.2.trans (by linarith only [hn])⟩
  have h₀ := hm 0 ⟨le_rfl,zero_le_one.trans hn⟩
  have hzm := hm z hz'
  refine ⟨?_,?_⟩
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact ⟨h₀.1,h₀.2.1⟩
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨hzm.1,hzm.2.1⟩
  have hφ (n : ℕ) : ez n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hq.1.le n,pow_le_one₀ hq.1.le hq.2.le⟩
  -- Identify the intensity derivative with the test held fixed first.
  obtain ⟨F,hF,hF',hFl⟩ := mixed hL1 hb hx hφ
  obtain ⟨ha,h3,he⟩ := generator_eq h_labelled_clock_generator_and_exact_remainder
    hL1 hb hx hlog hφ hF'
  have hbound' := hrem L hl₄ T hSt hstop hvar β hb hs ht' z ⟨hz.1.le,hz.2⟩
  simp only [test_cast] at hbound'
  obtain ⟨_,_,_,_,_,_,_,hr,hR⟩ := hbound'
  obtain ⟨hsrc,hcs,hlap⟩ := lap_test hL1 hb hx hu hax hsum hF.contDiffAt hr ha h3 z rfl hφ he
  refine ⟨hsrc,by rw [show ezC = _ from test_cast _ _]; exact hcs,?_⟩
  obtain ⟨hds,hdz,m,hm',heq⟩ := normalize hL1 hb hx hg hu hξ ha hn hz hFl hlap
  obtain ⟨hdH,_,hdH',_⟩ := hscalar L hl₆ T hSt hstop β hb hs ht' z hz.1 hz.2
  have hH := hbound hz hn hσ hX hzm.1 h₀.1
  have hs' : |sig β z| ≤ M := by
    simp only [sig,Real.toNNReal_coe]
    exact hzm.2.2.1.trans hσ
  rw [Real.rpow_one] at hi
  have hj := inv_scale hL1 hn hi hg
  have hp : lam ≤ lam ^ (min c 2 / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl hl₁'
      (show min c 2 / 2 ≤ 1 by linarith [min_le_right c 2])
  have hr' := rem_bound hB hl hl₁' (mul_pos hg hu) hξ hR
  -- Use exactly the same residual when taking the difference with twice H.
  have herr := err hM hA hD hl hp hrate hd hd' hj hH hs' (hm'.trans hσ) hr'
  have hh : H β z = clockHTransform L β z := by simp [H]
  rw [← hh] at heq herr
  obtain ⟨hdiffs,hxeq⟩ := subtract L hx sig H hds hdz hdH hdH' spatial scalar _ heq
  exact ⟨hdiffs,_,herr,heq,hxeq⟩

end Z6
