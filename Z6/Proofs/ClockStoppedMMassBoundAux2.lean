module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.EntryScalarVolumeLossTreeContractions
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
public import Z6.Proofs.ClockStoppedMMassBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Volume clock mass on a forward unit interval

A single comparison function combines the volume forcing with the generator tested at one. Its
clock term has a linearly decreasing weight, so only the initial mass occurs in its endpoint
difference. Here ratio is λ times the normalized mass M. For the right endpoint E the comparison
function is (E − t) M − v/λ. Its time derivative is bounded below because the term from the volume
forcing cancels the possible loss of six copies of λ M.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary1401

private noncomputable def denom (L : ℕ) (x : ℝ) : ℝ :=
  Real.exp (2 * Real.log (flowG L x) + 5 * flowTime L x + Real.log (flowV L x))

private noncomputable def ratio (L : ℕ) (x : ℝ) : ℝ := raw L x / denom L x

private theorem denom_eq {L : ℕ} {x : ℝ} (hx : ENNReal.ofReal x < criticalIntensity L)
    (hG : 0 < flowG L x) :
    denom L x = flowG L x ^ 2 * chiReal L x ^ 3 * zetaReal L x := by
  have hχ := chiReal_pos hx
  rw [denom, Real.exp_add, Real.exp_add, flowTime,
    show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num,
    show (5 : ℝ) = (↑(5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hG, Real.exp_log hχ, Real.exp_log (flowV_pos hx), flowV]
  field_simp

private theorem time_diff {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (ha : 0 < flowG L x * chiReal L x)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x := by
  rw [Auxiliary755.timeDeriv_eq_deriv f hx hc, div_mul_cancel₀ _ ha.ne']
  exact hf.hasDerivAt

private theorem dt {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
  rw [← Auxiliary755.deriv_flowTime hx hc]
  exact (Auxiliary755.differentiableAt_flowTime hx hc).hasDerivAt

private theorem denom_diff {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (ha : 0 < flowG L x * chiReal L x)
    (hg : DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x)
    (hv : DifferentiableAt ℝ (fun y => Real.log (flowV L y)) x) :
    HasDerivAt (denom L)
      (denom L x * ((2 * gRate L x + 5 + vRate L x) * (flowG L x * chiReal L x))) x := by
  have he := ((((time_diff hx hc ha hg).const_mul 2).fun_add
    ((dt hx hc).const_mul 5)).fun_add (time_diff hx hc ha hv)).exp
  unfold denom gRate vRate
  convert he using 1
  ring

private theorem slope_lower {X D Y a m v g C l : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hX : 0 ≤ X) (hg : g ≤ 0) (hv : v ≤ 0)
    (hY : -(C * l) * (a * D) ≤ Y)
    (hm : m = (Y * D - X * (D * ((2 * g + 5 + v) * a))) / D ^ 2) :
    (-5 * (X / D) - C * l) * a ≤ m := by
  rw [hm, le_div_iff₀ (sq_pos_of_pos hD)]
  have hneg : (2 * g + v) * (X * D * a) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have he : (-5 * (X / D) - C * l) * a * D ^ 2 =
      -5 * X * a * D - C * l * a * D ^ 2 := by field_simp
  rw [he]
  linarith only [hneg, mul_le_mul_of_nonneg_right hY hD.le]

private theorem ratio_diff {L : ℕ} {x C Y : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (ha : 0 < flowG L x * chiReal L x)
    (hg : DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x)
    (hv : DifferentiableAt ℝ (fun y => Real.log (flowV L y)) x)
    (hg' : gRate L x ≤ 0) (hv' : vRate L x ≤ 0)
    (hd : HasDerivAt (raw L) Y x)
    (hY : -(C * flowLambda L x) * (flowG L x * chiReal L x * denom L x) ≤ Y) :
    ∃ m, HasDerivAt (ratio L) m x ∧
      (-5 * ratio L x - C * flowLambda L x) * (flowG L x * chiReal L x) ≤ m := by
  have hD : 0 < denom L x := Real.exp_pos _
  have hX : 0 ≤ raw L x := integral_nonneg fun _ => zero_le_one
  exact ⟨_, hd.fun_div (denom_diff hx hc ha hg hv) hD.ne',
    slope_lower ha hD hX hg' hv' hY rfl⟩

private noncomputable def comparison (L : ℕ) (E x : ℝ) : ℝ :=
  ((E - flowTime L x) * ratio L x - vRate L x) / flowLambda L x

private theorem compare_algebra {a r l w m d v dl C B : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hl : 0 < l) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hv : v ≤ 0) (hdl : dl ≤ 0) (hC : 0 ≤ C)
    (hm : (-5 * r - C * l) * a ≤ m) (hd : d + 6 * r ≤ B * l) :
    -(C + B) * a ≤
      (((-a * r + w * m) - d * a) * l - (w * r - v) * (dl * a)) / l ^ 2 := by
  have hm' : (-5 * r - C * l) * a ≤ w * m := by
    have hn : (-5 * r - C * l) * a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) ha.le
    exact (le_mul_of_le_one_left hn hw').trans (mul_le_mul_of_nonneg_left hm hw)
  have hnum : -(C + B) * a * l ≤ -a * r + w * m - d * a := by
    linarith only [hm', mul_le_mul_of_nonneg_right hd ha.le]
  rw [le_div_iff₀ (sq_pos_of_pos hl), sq, ← mul_assoc]
  have hn : (w * r - v) * (dl * a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (mul_nonpos_of_nonpos_of_nonneg hdl ha.le)
  linarith only [hn, mul_le_mul_of_nonneg_right hnum hl.le]

private theorem compare_deriv {L : ℕ} {E x C B : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (ha : 0 < flowG L x * chiReal L x)
    (hw : 0 ≤ E - flowTime L x) (hw' : E - flowTime L x ≤ 1)
    (hl : 0 < flowLambda L x) (hld : DifferentiableAt ℝ (flowLambda L) x)
    (hdl : timeDeriv L (flowLambda L) x ≤ 0)
    (hv : vRate L x ≤ 0) (hvd : DifferentiableAt ℝ (vRate L) x)
    (hd : timeDeriv L (vRate L) x + 6 * ratio L x ≤ B * flowLambda L x)
    (hC : 0 ≤ C)
    (hm : ∃ m, HasDerivAt (ratio L) m x ∧
      (-5 * ratio L x - C * flowLambda L x) * (flowG L x * chiReal L x) ≤ m) :
    DifferentiableAt ℝ (comparison L E) x ∧
      -(C + B) ≤ timeDeriv L (comparison L E) x := by
  obtain ⟨m, hm, hm'⟩ := hm
  have he := ((((dt hx hc).const_sub E).fun_mul hm).fun_sub
    (time_diff hx hc ha hvd)).fun_div (time_diff hx hc ha hld) hl.ne'
  refine ⟨he.differentiableAt, ?_⟩
  rw [Auxiliary755.timeDeriv_eq_deriv _ hx hc, le_div_iff₀ ha]
  unfold comparison
  rw [he.deriv]
  have hr : 0 ≤ ratio L x :=
    div_nonneg (integral_nonneg fun _ => zero_le_one) (Real.exp_pos _).le
  exact compare_algebra ha hr hl hw hw' hv hdl hC hm' hd

private theorem forward {L : ℕ} (hL : 1 ≤ L) {x : ℝ}
    (hc : ENNReal.ofReal x < criticalIntensity L) :
    ∃ y : ℝ, x < y ∧ ENNReal.ofReal y < criticalIntensity L ∧
      flowTime L y = flowTime L x + 1 := by
  have hbij := Auxiliary2967.chi_bijection_from_mean hL fun _ h =>
    (attachment_normalization hL h).2.2.2.1
  have hp : 0 ≤ flowTime L x := Real.log_nonneg (one_le_chiReal hc)
  have hh : flowTime L x + 1 ∈ flowTime L '' {b : ℝ | 0 ≤ b ∧
      ENNReal.ofReal b < criticalIntensity L} := by
    rw [hbij.2.2]
    exact add_nonneg hp zero_le_one
  obtain ⟨y, ⟨hy, hcy⟩, he⟩ := hh
  exact ⟨y, lt_of_not_ge fun h => by linarith [Auxiliary755.flowTime_mono hy h hc], hcy, he⟩

private theorem interval_bound {L : ℕ} (hL : 1 ≤ L) {x T C : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (hT : flowTime L x ≤ T - 1)
    (h : ∀ b : ℝ, 0 < b → ENNReal.ofReal b < criticalIntensity L →
      flowTime L x ≤ flowTime L b → flowTime L b ≤ T →
      let E := flowTime L x + 1
      flowTime L b ≤ E →
      -7 ≤ vRate L b / flowLambda L b ∧ vRate L b / flowLambda L b ≤ 0 ∧
      DifferentiableAt ℝ (comparison L E) b ∧ -C ≤ timeDeriv L (comparison L E) b) :
    ratio L x / flowLambda L x ≤ C + 7 := by
  obtain ⟨y, hxy, hy, he⟩ := forward hL hc
  have hf (b : ℝ) (hb : b ∈ Icc x y) := by
    have hb' := Auxiliary755.carrier_mono hb.2 hy
    have ht := Auxiliary755.flowTime_mono (hx.le.trans hb.1) hb.2 hy
    exact h b (hx.trans_le hb.1) hb' (Auxiliary755.flowTime_mono hx.le hb.1 hb')
      (by linarith) (ht.trans he.le)
  obtain ⟨z, hz, hz'⟩ := Auxiliary755.exists_mvt (f := comparison L (flowTime L x + 1)) hx hxy hy
    (fun b hb => (hf b hb).2.2.1.continuousAt.continuousWithinAt)
    (fun b hb => (hf b (Ioo_subset_Icc_self hb)).2.2.1) (fun b hb => by
      have hg := Auxiliary243.flowG_pos hL (β := b.toNNReal) (Auxiliary755.carrier_mono hb.2.le hy)
      rwa [Real.coe_toNNReal _ (hx.trans hb.1).le] at hg)
  have hz'' := (hf z (Ioo_subset_Icc_self hz)).2.2.2
  rw [he, add_sub_cancel_left, one_mul] at hz'
  have hd := hz''.trans_eq hz'.symm
  simp only [comparison, he, sub_self, zero_mul, zero_sub, neg_div, add_sub_cancel_left,
    one_mul, sub_div] at hd
  linarith only [hd, (hf x (left_mem_Icc.mpr hxy.le)).2.1, (hf y (right_mem_Icc.mpr hxy.le)).1]

private theorem forcing_bound {g v l d V W P X D C c : ℝ} (hD : 0 < D)
    (hl : 0 < l) (hl' : l ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hg : -4 * l ≤ g) (hg' : g ≤ 0) (hv : -7 * l ≤ v) (hv' : v ≤ 0)
    (hP : 0 ≤ P) (hvar : V + |W| ≤ C * l ^ (1 + c))
    (hd : d + (1 + g + v / 3) * v = 6 * V + 6 * W - (3 * P + 6 * X) / D - 3 * g) :
    d + 6 * (X / D) ≤ (6 * C + 19) * l := by
  have hh : V + W ≤ C * l := by
    refine (add_le_add_right (le_abs_self W) _).trans (hvar.trans ?_)
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl hl'
        (show (1 : ℝ) ≤ 1 + c by linarith)) hC.le
  have hp := div_nonneg hP hD.le
  have hu : (3 * P + 6 * X) / D = 3 * (P / D) + 6 * (X / D) := by ring
  rw [hu] at hd
  linarith only [hd, hh, hp, hg, hv, mul_nonneg_of_nonpos_of_nonpos hg' hv', sq_nonneg v]

private theorem rem_lower {a U z l c C RH RM : ℝ} (ha : 0 < a) (hU : 0 < U)
    (hz : 0 < z) (hl : 0 < l) (hl' : l ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hr : |RH| / (a * U) + |RM| / (a * U * z) ≤ C * l ^ c) :
    -C * (a * U * z) ≤ RM := by
  have h : |RM| / (a * U * z) ≤ C :=
    (le_add_of_nonneg_left (by positivity)).trans (hr.trans
      (mul_le_of_le_one_right hC.le (Real.rpow_le_one hl.le hl' hc.le)))
  have hh := (abs_le.mp ((div_le_iff₀ (by positivity)).mp h)).1
  rwa [neg_mul]

private theorem rhs_lower {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hg : 0 < flowG L β) (hχ : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hU : 0 < cycleUnitU L β 2) (hv : -3 ≤ vRate L β) :
    0 ≤ 3 * flowG L β * chiReal L β * raw L β +
        switchingFactor L β * (∫ N, clockGeneratorTest (fun _ => (1 : ℝ)) N
          ∂(clockMuZH L β + clockMuK L β)) +
        flowG L β * (volumeMoment L β 2).toReal * (1 + vRate L β / 3) *
          (∫ _ : ℕ, (1 : ℝ) ∂clockMuH L (β : ℝ).toNNReal) +
        cycleUnitU L β 3 * zetaReal L β * clockVolumeSource L β (fun _ => (1 : ℝ)) := by
  have hsw : 0 ≤ switchingFactor L β := div_nonneg (entryJ_pos hL).le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg β.2 (entryJ_pos hL).le)))
  have h3 : 0 ≤ cycleUnitU L β 3 := by
    rw [show 3 = 2 + 1 from rfl, cycleUnitU_succ]
    positivity
  have hm : 0 ≤ raw L β := integral_nonneg fun _ => zero_le_one
  refine add_nonneg (add_nonneg (add_nonneg (by positivity) (mul_nonneg hsw
    (integral_nonneg fun N => ?_))) (mul_nonneg (mul_nonneg
      (mul_nonneg hg.le ENNReal.toReal_nonneg) (by linarith)) (integral_nonneg fun _ => zero_le_one)))
    (mul_nonneg (mul_nonneg h3 hz.le) (integral_nonneg fun p => ?_))
  · simp [clockGeneratorTest]
    positivity
  · simpa only [Pi.zero_apply, RCLike.ofReal_real_eq_id, id_eq, mul_one] using
      div_nonneg (Nat.cast_nonneg (α := ℝ) p.2.1) hz.le

private theorem rates {g v l δ : ℝ} (hl : 0 < l) (hδ : δ ≤ 1e-8)
    (hg : |g / l + 3| ≤ δ) (hv : |v / l + 6| ≤ δ) :
    -7 ≤ v / l ∧ v / l ≤ 0 ∧ -4 * l ≤ g ∧ g ≤ 0 ∧ -7 * l ≤ v ∧ v ≤ 0 := by
  rw [abs_le] at hg hv
  have h₁ : -7 ≤ v / l := by linarith
  have h₂ : v / l ≤ 0 := by linarith
  exact ⟨h₁, h₂, (le_div_iff₀ hl).mp (by linarith),
    by simpa using (div_le_iff₀ hl).mp (show g / l ≤ 0 by linarith),
    (le_div_iff₀ hl).mp h₁, by simpa using (div_le_iff₀ hl).mp h₂⟩

theorem mass_finite_subcritical {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockM L β univ < ⊤ := by
  by_cases hU : 0 < cycleUnitU L β 2 * zetaReal L β
  · exact (mass_M hβ (entry_scalar_volume_loss_tree_contractions hβ).2.2.2.1 hU).1
  · have hscale : ENNReal.ofReal ((cycleUnitU L β 2 * zetaReal L β)⁻¹) = 0 :=
      ENNReal.ofReal_of_nonpos (inv_nonpos.mpr (le_of_not_gt hU))
    rw [clockM, clockK, hscale]
    simp

/-- Subcritical moment integrability gives finiteness. For the uniform bound the concentration and
normalized generator estimates are applied at the same contraction tolerance. -/
theorem reduction
    (h_exact_forcing_identities :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
        lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        gRate L β = 2 * (eta1 L β).toReal -
          ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
            boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2 =
          6 * secondBiasedVar L β (attachRate L β 1) +
            6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
            (3 * (lossP2 L β).toReal +
                6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                  boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
              (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        Integrable (fun ω => finLift (fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
        derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
          (4 * clusterAverageReal L β (finLift fun A =>
                ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                    ((attachSecondMoment L β A).toReal -
                      flowG L β * chiReal L β * clusterInertia A) -
                  ‖attachFirstMoment L β A‖ ^ 2) -
              ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (h_stopped_attachment_and_fourier_concentration :
      ∀ (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ),
        0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ), c = ((1 / 250 : ℝ) / 8) / 32 ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryStrictVariance Ce L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let D₁ := attachRate L β 1
            let D₂ := attachRate L β 2
            let mean₁ := secondBiasedMean L β D₁
            let n₁ := fun A => D₁ A - volumeBiasedReal L β (finLift D₁)
            let n₂ := fun A => D₂ A - volumeBiasedReal L β (finLift D₂)
            let root (ω : Bond → Bool) := cluster ω (0 : Fin 6 → ℤ)
            let b (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
              ((root ω).encard : ℝ≥0∞).toReal ^ 2 * finLift f (root ω)
            let p (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
              ((root ω).encard : ℝ≥0∞).toReal * finLift f (root ω)
            (eta1 L β + eta2 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
              ENNReal.ofReal (C * lam ^ (1 + c))) ∧
            Integrable (b D₁) (percolationMeasure L β) ∧
            Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
            Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
            Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
            secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c))
    (h_scalar_evolution :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
        timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
          (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
              2 / 3 * vRate L β ^ 2) - 3 * gRate L β) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
        timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
          (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
            2 * gRate L β) ∧
      (DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β))
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
    (h_clock_scalar_and_volume_merger_generator :
      let equations (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (RH RM : ℝ) : Prop :=
        let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
        let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
        let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
        let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
        let Hrhs (b : ℝ≥0) :=
          2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
            cycleUnitU L b 3 * clockCycleSource L b φ
        let Mrhs (b : ℝ≥0) :=
          3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
            flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
            cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
        let Md (j : ℕ+) (A B : Set Site) :=
          ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let pairH := pair (fun A B => Y A B * Md 1 A B)
        let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
        Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
        Integrable φ (clockMuZH L β + clockMuK L β) ∧
        Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
          (F18.sourceLaw L β) ∧
        DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
        clockDiscreteLip φ < ⊤ ∧ pairH < ⊤ ∧ pairM < ⊤ ∧
        HasDerivWithinAt H (Hrhs β + RH) (Set.Ici 0) (β : ℝ) ∧
        HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
        |RH| ≤ (⨆ N, |φ N|) * clockRhoH L β +
          clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * pairH.toReal ∧
        |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
          clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal
      (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
        ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
          ∃ RH RM : ℝ, equations L β φ RH RM) ∧
      (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
            ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
              let G := flowG L β
              let χ := chiReal L β
              let ζ := zetaReal L β
              let U₂ := cycleUnitU L β 2
              0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧
              ∃ RH RM : ℝ, equations L β φ RH RM ∧
                |RH| / (G * χ * U₂) + |RM| / (G * χ * U₂ * ζ) ≤
                  C * flowLambda L β ^ c * ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal)))
    (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    (∀ L ≥ 1, ∀ β : ℝ≥0, 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
      clockM L β Set.univ < ⊤) ∧
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C := by
  have htest : BddAbove (Set.range fun _ : ℕ => |(1 : ℝ)|) := ⟨1, by simp⟩
  have hgen := h_clock_scalar_and_volume_merger_generator.2
  constructor
  · intro L _ β _ hβ
    exact mass_finite_subcritical hβ
  intro Cb Abs loss decay win power width
  obtain ⟨c, hc, _, hcon⟩ := h_stopped_attachment_and_fourier_concentration
    δ c₀ Ce K K' hc₀ hc₀₁ hδ Cb Abs loss decay win power width
  obtain ⟨τ₁, ht₁, hcon⟩ := hcon (max 2 M_B)
  obtain ⟨p, hp, τ₂, ht₂, hgen⟩ := hgen δ M_B c₀ K K' hδ hc₀ hc₀₁
    Cb Abs loss decay win power width
  refine ⟨min τ₁ τ₂, lt_min ht₁ ht₂, ?_⟩
  intro τ ht hτ look order i j k R a rr rt cut I w op pr mark form c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  obtain ⟨A, hA, L₁, hcon⟩ := hcon τ ht (le_min_iff.mp hτ).1 look order i j k
    R a rr rt cut I w op pr mark form c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  obtain ⟨B, hB, L₂, hgen⟩ := hgen τ ht (le_min_iff.mp hτ).2 look order i j k
    R a rr rt cut I w op pr mark form c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  obtain ⟨_, _, _, _, hscl⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, L₃, hscl⟩ := hscl 0
  obtain ⟨L₄, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨B + (6 * A + 19) + 7, by positivity, L₁ + L₂ + L₃ + L₄ + 1, ?_⟩
  intro L hL T H stop var β hβ hs hT
  have hL1 : 1 ≤ L := by omega
  specialize hcon L (by omega) T H var
  specialize hgen L (by omega) T H stop
  specialize hscl L (by omega) T H.1 stop
  specialize hsmall L (by omega) hL1
  have hx : 0 < (β : ℝ) := Auxiliary755.pos_of_flowTime_pos β.2
    (zero_lt_one.trans_le ((Auxiliary269.one_le_entryS0 hL1).trans hs))
  have hbc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hgb := Auxiliary243.flowG_pos hL1 hβ
  have hzb := zero_lt_one.trans_le (one_le_zetaReal hbc)
  have hlb := flowLambda_pos hL1 hx hbc
  have hχb := chiReal_pos hbc
  have hub : 0 < cycleUnitU L β 2 := by rw [cycleUnitU_two]; positivity
  have hint := (h_exact_forcing_identities L hL1 β (by exact_mod_cast hx) hβ).2.1.2.2.2.1
  obtain ⟨hf, heq, _⟩ := mass_M hβ hint (mul_pos hub hzb)
  refine ⟨hf, ?_⟩
  have hratio : clockMTransform L β (0 : ℝ) = ratio L β / flowLambda L β := by
    rw [heq, ratio, denom_eq hbc hgb, cycleUnitU_two]
    ring
  rw [hratio]
  apply interval_bound hL1 hx hbc hT
  intro x hx' hcx htx hTx E hE
  have hcoe := Real.coe_toNNReal x hx'.le
  rw [← hcoe] at htx hTx hE ⊢
  let b := x.toNNReal
  have hb : (b : ℝ≥0∞) < criticalIntensity L := hcx
  have hb0 : 0 < (b : ℝ) := hcoe.symm ▸ hx'
  have hb' : 0 < b := by exact_mod_cast hb0
  have hcb : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hsb := hs.trans htx
  obtain ⟨hg, hv, _, hld, hl, _, _, _, hd, _⟩ := hscl b hb hsb hTx
  have hls := (Auxiliary269.lambda_le_of_stopped hL1 H.1 hb hsb hTx).2.trans hsmall
  have hl1 : flowLambda L b ≤ 1 := by linarith
  obtain ⟨hgr, hvr, _⟩ := stop.1.2.2.2 b b.2 hcb hsb hTx
  obtain ⟨hv₁, hv₂, hg₃, hg₄, hv₃, hv₄⟩ := rates hl hδ hgr hvr
  obtain ⟨_, _, _, _, _, _, hvar⟩ := hcon b hb hsb hTx
  obtain ⟨ha, hU, hz, RH, RM, he, hr⟩ := hgen b hb hsb hTx (fun _ => 1) htest
  obtain ⟨_, _, _, hint, hfv⟩ := (h_exact_forcing_identities L hL1 b hb' hb).2.1
  obtain ⟨_, _, hvd, hevo⟩ := (h_scalar_evolution L hL1 b hb' hb).1
  refine ⟨hv₁, hv₂, compare_deriv (C := B) (B := 6 * A + 19) hb0 hcb ha
    (sub_nonneg.mpr hE) (by unfold E; linarith only [htx]) hl hld
    (by nlinarith only [hd, sq_nonneg (flowLambda L b)]) hv₄
    (hvd.differentiableAt (Ici_mem_nhds hb0)) ?_ hB.le ?_⟩
  · have hraw := (mass_M hb hint (mul_pos hU hz)).2.2
    rw [hfv, ← hraw] at hevo
    rw [ratio, denom_eq hcb (Auxiliary243.flowG_pos hL1 hb)]
    have hg0 := Auxiliary243.flowG_pos hL1 hb
    have hχ := chiReal_pos hcb
    exact forcing_bound (by positivity) hl hl1 hc hA hg₃ hg₄ hv₃ hv₄
      ENNReal.toReal_nonneg hvar hevo
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hder, _⟩ := he
    have hg0 := Auxiliary243.flowG_pos hL1 hb
    have hχ := chiReal_pos hcb
    refine ratio_diff hb0 hcb ha hg hv hg₄ hv₄
      (hder.hasDerivAt (Ici_mem_nhds hb0)) ?_
    simp only [abs_one, ciSup_const, clockDiscreteLip, sub_self, eNorm_zero,
      ENNReal.toReal_zero, mul_zero, add_zero, mul_one] at hr
    have hrem := rem_lower ha hU hz hl hl1 hp hB hr
    have hsigned := rhs_lower hL1 hg0 hχ hz hU (by linarith only [hv₃, hls])
    refine le_trans ?_ (le_add_of_nonneg_left hsigned)
    rw [denom_eq hcb hg0]
    rw [cycleUnitU_two] at hrem
    convert hrem using 1
    ring

end Auxiliary1401
end Z6
