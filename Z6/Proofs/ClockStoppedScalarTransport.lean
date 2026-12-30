module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Foundations.Rerooting
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import all Z6.Proofs.NormalizedScalarPathDeficitEquations
import all Z6.Proofs.StoppedSpatialClockTransportEquationsAux
import all Z6.Proofs.StoppedSpatialClockTransportEquations

/-!
# Stopped scalar clock transport

We use the unrestricted generator for continuity of bounded tests, the stopped generator for the
two remainders and the scale estimates for the rate terms.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary1215

open Set Auxiliary782

private theorem bdd {φ : ℕ → ℝ} {D : ℝ} (h : ∀ i, φ i ∈ Icc 0 D) :
    BddAbove (Set.range fun i => |φ i|) := by
  refine ⟨D, forall_mem_range.2 fun i => ?_⟩
  rw [abs_of_nonneg (h i).1]
  exact (h i).2

private theorem int {μ : Measure ℕ} [IsFiniteMeasure μ] {φ : ℕ → ℝ} {D : ℝ}
    (h : ∀ i, φ i ∈ Icc 0 D) : Integrable φ μ := by
  refine (integrable_const D).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun i => ?_)
  rw [Real.norm_of_nonneg (h i).1]
  exact (h i).2

-- continuity against each bounded test, including the diagonal difference.
private theorem moving {μ : ℝ → Measure ℕ} {x q v d : ℝ} {r : ℝ → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, IsFiniteMeasure (μ y))
    (hc : ∀ φ : ℕ → ℝ, BddAbove (Set.range fun i => |φ i|) →
      ContinuousAt (fun y => ∫ i, φ i ∂μ y) x)
    (hq : q ∈ Ioo 0 1) (hr₀ : r x = q) (hr : HasDerivAt r v x)
    (hd : HasDerivAt (fun y => ∫ i, q^i ∂μ y) d x) :
    HasDerivAt (fun y => ∫ i, r y ^ i ∂μ y)
      (d + v * ∫ i, dd q q i ∂μ x) x := by
  obtain ⟨s,hqs,hs⟩ := exists_between hq.2
  have hq' : q ∈ Icc 0 s := ⟨hq.1.le,hqs.le⟩
  have he := (hr.continuousAt.eventually
    (Icc_mem_nhds (hr₀.symm ▸ hq.1) (hr₀.symm ▸ hqs))).and hf
  let W (y : ℝ) (ψ : ℕ → ℝ) := ∫ i, ψ i ∂μ y
  let g y := W y (dd q (r y))
  have hg : Tendsto g (𝓝 x) (𝓝 (W x (dd q q))) := by
    have h₁ := (hc _ (bdd (dd_bound hq' hq' hs))).tendsto
    have h₂ := (hc (fun _ => 1) (by simp)).tendsto
    have hzero : Tendsto (fun y => W y (fun _ => 1) * (|r y-q| * (1-s)⁻¹ ^ 2)) (𝓝 x) (𝓝 0) := by
      simpa only [hr₀, sub_self, abs_zero, zero_mul, mul_zero] using
        h₂.mul ((hr.continuousAt.tendsto.sub_const q).abs.mul_const ((1-s)⁻¹ ^ 2))
    have hdiff : Tendsto (fun y => g y - W y (dd q q)) (𝓝 x) (𝓝 0) := by
      apply squeeze_zero_norm' _ hzero
      filter_upwards [he] with y hy
      obtain ⟨hy,hfin⟩ := hy
      have h₃ := int (μ := μ y) (dd_bound hq' hy hs)
      have h₄ := int (μ := μ y) (dd_bound hq' hq' hs)
      unfold g W
      rw [← integral_sub h₃ h₄,← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (h₃.sub h₄).norm
        ((integrable_const (1:ℝ)).mul_const _) fun i => ?_)
      simpa only [one_mul,Real.norm_eq_abs] using dd_close hq' hy hs i
    simpa [W] using hdiff.add h₁
  rw [hasDerivAt_iff_tendsto_slope] at hd hr ⊢
  refine (hd.add (hr.mul (hg.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
  obtain ⟨hy,hfin⟩ := hy
  have hp (i : ℕ) : q^i ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hq.1.le _,pow_le_one₀ hq.1.le hq.2.le⟩
  have heq : (∫ i, r y^i ∂μ y) = (∫ i, q^i ∂μ y) + (r y-q) * g y := by
    unfold g W
    rw [← integral_const_mul, ← integral_add (int hp) ((int (dd_bound hq' hy hs)).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun i => ?_)
    rw [sub_eq_iff_eq_add.mp (dd_id q (r y) i).1,add_comm]
  simp only [slope_def_field,hr₀,heq]
  ring

-- Integrate the two geometric identities and control both the test and
-- its logarithmic derivative by the mass of the constant test.
private theorem sum_test (μ : Measure ℕ) [IsFiniteMeasure μ] {q : ℝ} (hq : q ∈ Ioo 0 1) :
    let W (φ : ℕ → ℝ) := ∫ i, φ i ∂μ
    let ψ (n : ℕ) := q ^ n
    let d := W (dd q q)
    0 ≤ d ∧ d ≤ W (fun _ => 1) * (1-q)⁻¹ ∧
    |W ψ| ≤ W (fun _ => 1) ∧
    W (clockGeneratorTest ψ) = q * d + 2 / (1-q) * (W (fun _ => 1) - W ψ) := by
  intro W ψ d
  have hd := dd_bound (q := q) (s := q) (r := q) ⟨hq.1.le,le_rfl⟩ ⟨hq.1.le,le_rfl⟩ hq.2
  have hi := int (μ := μ) hd
  have h₁ : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have hp (i : ℕ) : ψ i ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hq.1.le _,pow_le_one₀ hq.1.le hq.2.le⟩
  have h₂ := int (μ := μ) hp
  unfold d W
  refine ⟨integral_nonneg fun i => (hd i).1, ?_, ?_, ?_⟩
  · rw [← integral_mul_const]
    exact integral_mono hi (h₁.mul_const _) fun i => (hd i).2.trans_eq (one_mul _).symm
  · rw [abs_of_nonneg (integral_nonneg fun i => (hp i).1)]
    exact integral_mono h₂ h₁ fun i => (hp i).2
  erw [← integral_sub h₁ h₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) ((h₁.sub h₂).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun i => ?_)
  have he (n : ℕ) : ∑ i ∈ Finset.range n, ψ i = (q^n - 1)/(q - 1) := geom_sum_eq hq.2.ne _
  simp only [clockGeneratorTest, he, ψ, (dd_id q q _).2, Pi.sub_apply]
  have h : 0 < 1-q := sub_pos.mpr hq.2
  rw [show q-1 = -(1-q) by ring,div_neg]
  field_simp
  ring

private theorem test_estimates {z n : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2)) (hn : 1 ≤ n) :
    let φ := clockTest n z
    BddAbove (Set.range fun i => |φ i|) ∧
    (⨆ i, |φ i|) + n * (clockDiscreteLip φ).toReal ≤ 2 := by
  intro φ
  have hq := test_range hz hn
  have hp := zero_lt_one.trans_le hn
  have hφ (i : ℕ) : φ i ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hq.1.le _,pow_le_one₀ hq.1.le hq.2.le⟩
  have hb : (⨆ i, |φ i|) ≤ 1 :=
    ciSup_le fun i => (abs_of_nonneg (hφ i).1).trans_le (hφ i).2
  have hd : clockDiscreteLip φ ≤ ENNReal.ofReal (z/n) := by
    refine iSup_le fun i => ?_
    have he : φ (i+1) - φ i = -(φ i * (z/n)) := by
      change (1-z/n)^(i+1) - (1-z/n)^i = -((1-z/n)^i * (z/n))
      rw [pow_succ]; ring
    rw [he, ← ofReal_norm, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (hφ i).1 (div_pos hz.1 hp).le)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (div_pos hz.1 hp).le (hφ i).2)
  have h := ENNReal.toReal_le_of_le_ofReal (div_pos hz.1 hp).le hd
  have h' := (le_div_iff₀ hp).mp h
  exact ⟨bdd hφ, by linarith only [h',hb,hz.2]⟩

-- The term involving the switching factor cancels exactly.
private theorem transport_calc {g j n a G U S z R t d w w₀ k r : ℝ}
    (hn : 0 < n) (hg : 0 < G) (hu : 0 < U) (hz : 0 < z) (han : a * n = G)
    (ht : t + r * (w/U) = (a * ((1-z/n)*d + 2 / (1-(1-z/n)) * (w₀-w)) +
        G*U*S + R + z/n * (G*(1+g)+a+j)*d) / (G*U)) :
    t + (1+z)*((-1/n)*d/U) + k*(w/U) =
      2*(w₀/U - w/U)/z + S +
      ((g+j/G)*(z/n*d/U) - (r-k)*(w/U) + R/(G*U)) := by
  rw [sub_sub_cancel, (eq_div_iff hn.ne').mpr han] at ht
  rw [eq_sub_of_add_eq ht]
  field_simp
  ring

variable {L : ℕ} {β : ℝ≥0}

-- Apply the same change of variables to both measures. Here a is the raw
-- growth coefficient, r+a the rate of the unit and k the transport coefficient.
private theorem normalize (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < flowG L β * chiReal L β)
    (hn : 1 ≤ clockScale L β) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2))
    (μ : ℝ → Measure ℕ) (U : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ b, 0 < U b → ∀ w, F b w = (∫ i, clockTest (clockScale L b.toNNReal) w i ∂μ b) / U b)
    (hf : ∀ᶠ y in 𝓝 (β:ℝ), IsFiniteMeasure (μ y))
    (hc : ∀ φ : ℕ → ℝ, BddAbove (Set.range fun i => |φ i|) →
      ContinuousAt (fun y => ∫ i, φ i ∂μ y) (β:ℝ))
    {r a y : ℝ} (k S R : ℝ)
    (hu : Auxiliary564.RateAt β U (flowG L β * chiReal L β * (r + a))) (hp : 0 < U β)
    (hd : HasDerivAt (fun b => ∫ i, clockTest (clockScale L β) z i ∂μ b) y (β:ℝ))
    (he : let φ := clockTest (clockScale L β) z
          let G := flowG L β * chiReal L β
          y = a * G * (∫ i, φ i ∂μ β) + switchingFactor L β *
            (∫ i, clockGeneratorTest φ i ∂μ β) + G * U β * S + R) :
    let G := flowG L β * chiReal L β
    DifferentiableAt ℝ (fun b => F b z) (β:ℝ) ∧ DifferentiableAt ℝ (F β) z ∧
    |F β z| ≤ F β 0 ∧ ∃ m : ℝ, |m| ≤ F β 0 ∧
      timeDeriv L (fun b => F b z) β + (1+z)*deriv (F β) z + k*F β z =
        2*(F β 0 - F β z)/z + S +
        ((gRate L β + entryJ L/G)*m - (r-k)*F β z + R/(G*U β)) := by
  intro G
  let n := clockScale L β
  let q := 1-z/n
  let W (φ : ℕ → ℝ) := ∫ i, φ i ∂μ β
  let d := W (dd q q)
  have hq : q ∈ Ioo (0:ℝ) 1 := test_range hz hn
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hcrit : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hfin := hf.self_of_nhds
  have hr := ratio_deriv hL hb hx hg z
  have ht := moving hf hc hq (by simp [q,n]) hr hd
  obtain ⟨h₁,h₂⟩ := Auxiliary564.divide hx hcrit hg hu hp ht
  have hEq : (fun b => F b z) =ᶠ[𝓝 (β:ℝ)]
      (fun b => (∫ i, (1-z/clockScale L b.toNNReal)^i ∂μ b) / U b) := by
    filter_upwards [HasDerivAt.continuousAt hu |>.eventually (lt_mem_nhds hp)] with b hb'
    exact hF b hb' z
  have he₁ : F β = fun w => W (fun i => (1-w/n)^i) / U β := by
    funext w
    rw [hF β hp, Real.toNNReal_coe]
    rfl
  have hv : HasDerivAt (fun w : ℝ => 1 - w / n) (-1/n) z := by
    simpa only [neg_div] using ((hasDerivAt_id' z).div_const n).const_sub 1
  have hz' := moving (r := fun w => 1-w/n) (x := z) (μ := fun _ => μ β) (Eventually.of_forall fun _ => hfin)
    (fun _ _ => continuousAt_const) hq rfl hv (hasDerivAt_const z _)
  have hdz : HasDerivAt (F β) ((-1/n)*d/U β) z := by
    rw [he₁]
    simpa only [zero_add] using hz'.div_const (U β)
  obtain ⟨hd₀,hd₁,hw,hgen⟩ := sum_test (μ β) hq
  have he₀ : F β 0 = W (fun _ => 1) / U β := by simp [he₁]
  have hez : F β z = W (fun i => q^i) / U β := congrFun he₁ z
  refine ⟨hEq.differentiableAt_iff.mpr h₁,hdz.differentiableAt,?_,z/n*d/U β,?_,?_⟩
  · rw [hez,he₀,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right hw hp.le
  · have hq₀ : 1-q = z/n := sub_sub_cancel ..
    have hp' := div_pos hz.1 hn'
    rw [he₀,abs_of_nonneg (div_nonneg (mul_nonneg hp'.le hd₀) hp.le)]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [hq₀,← div_eq_mul_inv] at hd₁
    rw [mul_comm]; exact (le_div_iff₀ hp').mp hd₁
  have he' : y = a * G * W (fun i => q^i) + switchingFactor L β *
      (q*d + 2/(1-q)*(W (fun _ => 1) - W (fun i => q^i))) + G * U β * S + R := by
    rw [← show W (clockGeneratorTest (fun i => q^i)) =
      q*d + 2/(1-q)*(W (fun _ => 1) - W (fun i => q^i)) from hgen]
    exact he
  have han : switchingFactor L β * n = G := by
    have ha : switchingFactor L β ≠ 0 := by
      intro h
      simp [n,clockScale,h] at hn'
    unfold n clockScale G; field_simp
  rw [hdz.deriv,hez,he₀,timeDeriv,hEq.derivWithin_eq_of_nhds]
  refine transport_calc hn' hg hp hz.1 han ?_
  simp only [Real.toNNReal_coe,he'] at h₂
  refine h₂.trans ?_
  congr 1
  unfold d q n W G
  ring

private theorem clockM_eq (L : ℕ) (b : ℝ≥0) :
    clockM L b = ENNReal.ofReal ((cycleUnitU L b 2 * zetaReal L b)⁻¹) •
      (clockMuZH L b + clockMuK L b) := by
  rw [smul_add]
  rfl

private theorem H_eq (L : ℕ) (b : ℝ) (hp : 0 < cycleUnitU L b.toNNReal 2) (w : ℝ) :
    clockHTransform L b.toNNReal w =
      (∫ i, clockTest (clockScale L b.toNNReal) w i ∂clockMuH L b.toNNReal) /
        cycleUnitU L b.toNNReal 2 := by
  rw [clockHTransform, clockH, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, div_eq_inv_mul]

private theorem M_eq (L : ℕ) (b : ℝ)
    (hp : 0 < cycleUnitU L b.toNNReal 2 * zetaReal L b.toNNReal) (w : ℝ) :
    clockMTransform L b.toNNReal w =
      (∫ i, clockTest (clockScale L b.toNNReal) w i ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)) /
        (cycleUnitU L b.toNNReal 2 * zetaReal L b.toNNReal) := by
  rw [clockMTransform, clockM_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
    smul_eq_mul, div_eq_inv_mul]

private theorem error_bound {A B D l p g j b dl w w₀ h h₀ m R : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hl : 0 < l)
    (hg : |g| ≤ A*l) (hj : |j| ≤ D*l) (hb : |b| ≤ A*l)
    (hd : |dl| ≤ A*l) (hw : |w| ≤ w₀) (hm : |m| ≤ w₀) (hh : |h| ≤ h₀)
    (hR : |R| ≤ B * l^p * 2) :
    |(g+j)*m - (2*g+dl+b)*w + R + b/3*h| ≤
      (2*B+5*A+D) * (l^p + l*(h₀+w₀)) := by
  have hw₀ := (abs_nonneg _).trans hw
  have hh₀ := (abs_nonneg _).trans hh
  have h₁ : |(g+j)*m| ≤ (A*l+D*l)*w₀ := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le ..).trans (add_le_add hg hj)) hm (abs_nonneg _) (by positivity)
  have h₂ : |(2*g+dl+b)*w| ≤ 4*A*l*w₀ := by
    rw [abs_mul]
    refine mul_le_mul ?_ hw (abs_nonneg _) (by positivity)
    refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hg,hd,hb]
  have h₃ : |b/3*h| ≤ A*l*h₀ := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact mul_le_mul (by linarith only [hb,abs_nonneg b]) hh (abs_nonneg _) (by positivity)
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂)) hR)) h₃).trans ?_)
  linarith only [show 0 ≤ (5*A+D)*l^p by positivity, show 0 ≤ (2*B+4*A+D)*l*h₀ by positivity,
    show 0 ≤ 2*B*l*w₀ by positivity]

-- The scale estimate at exponent one and the entry upper bound for λ
-- put every stopped geometric ratio strictly between zero and one.
private theorem scale_small {c₀ D : ℝ} (hc₀ : 0 < c₀) (hD : 0 < D)
    (hJ : entryJ L ≤ c₀ / D) (hl : flowLambda L β ≤ c₀⁻¹ * entryJ L)
    (hn : 0 < clockScale L β) (hpos : 0 < (rangeCount L : ℝ) * flowG L β * chiReal L β)
    (hi : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
      D * flowLambda L β ^ (1:ℝ)) : 1 ≤ clockScale L β := by
  rw [Real.rpow_one] at hi
  apply (inv_le_one₀ hn).mp
  calc
    _ ≤ D * flowLambda L β := (le_add_of_nonneg_right (inv_pos.mpr hpos).le).trans hi
    _ ≤ D * (c₀⁻¹ * (c₀ / D)) := by gcongr; exact hl.trans (by gcongr)
    _ = 1 := by field_simp

-- The volume equation has an extra v H / 3 contribution to the error.
private theorem residuals {A B D c l g v u dl j h h₀ m m₀ z x y R S t₁ t₂ C V : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hl : 0 < l)
    (hrate : |g| + |v| + |u| ≤ A*l) (hd : 10*l^2 ≤ -dl) (hd' : -dl ≤ A*l^2)
    (hj : |j| ≤ D*l) (hh : |h| ≤ h₀) (hm : |m| ≤ m₀) (hx : |x| ≤ h₀) (hy : |y| ≤ m₀)
    (hR : |R| + |S| ≤ B*l^c*2)
    (h₁ : t₁ + 1*h = 2*(h₀-h)/z + C +
      ((g+j)*x - (1+(1+1)*g+dl/l-1)*h + R))
    (h₂ : t₂ + 2*m = 2*(m₀-m)/z + ((1+v/3)*h + V) +
      ((g+j)*y - (1+(1+1)*g+dl/l+1+v-2)*m + S)) :
    ∃ ρ₁ ρ₂ : ℝ,
      t₁ + h = 2*(h₀-h)/z + C + ρ₁ ∧
      t₂ + 2*m = 2*(m₀-m)/z + h + V + ρ₂ ∧
      |ρ₁| ≤ (2*B+5*A+D)*(l^c + l*h₀) ∧
      |ρ₂| ≤ (2*B+5*A+D)*(l^c + l*(h₀+m₀)) := by
  have hg : |g| ≤ A*l := by linarith only [hrate,abs_nonneg v,abs_nonneg u]
  have hv : |v| ≤ A*l := by linarith only [hrate,abs_nonneg g,abs_nonneg u]
  have hdl : |dl/l| ≤ A*l := by
    rw [abs_div,abs_of_pos hl,abs_of_nonpos (by linarith only [hd,sq_nonneg l] : dl ≤ 0)]
    exact (div_le_iff₀ hl).mpr (by linarith only [hd'])
  have er₁ := error_bound (h := 0) (h₀ := 0) (b := 0) hA hB hD hl hg hj
    (by rw [abs_zero]; positivity) hdl hh hx (by simp) ((le_add_of_nonneg_right (abs_nonneg S)).trans hR)
  have er₂ := error_bound hA hB hD hl hg hj hv hdl hm hy hh
    ((le_add_of_nonneg_left (abs_nonneg R)).trans hR)
  rw [zero_add] at er₁
  refine ⟨_,_,?_,?_,er₁,er₂⟩
  · linarith only [h₁]
  · linarith only [h₂]

private theorem pointwise (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < flowG L β * chiReal L β)
    (hu : 0 < cycleUnitU L β 2) (hζ : 0 < zetaReal L β)
    (hn : 1 ≤ clockScale L β) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2))
    {A B D c RH RM : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hl : 0 < flowLambda L β)
    (hrate : |gRate L β| + |vRate L β| + |uRate L β| ≤ A * flowLambda L β)
    (hd : 10 * flowLambda L β ^ 2 ≤ -timeDeriv L (flowLambda L) β)
    (hd' : -timeDeriv L (flowLambda L) β ≤ A * flowLambda L β ^ 2)
    (hj : |entryJ L / (flowG L β * chiReal L β)| ≤ D * flowLambda L β)
    (hf : ∀ᶠ b : ℝ in 𝓝 (β:ℝ), IsFiniteMeasure (clockMuH L b.toNNReal) ∧
      IsFiniteMeasure (clockMuZH L b.toNNReal + clockMuK L b.toNNReal))
    (hc : ∀ φ : ℕ → ℝ, BddAbove (Set.range fun i => |φ i|) →
      ContinuousAt (fun b : ℝ => ∫ i, φ i ∂clockMuH L b.toNNReal) (β:ℝ) ∧
      ContinuousAt (fun b : ℝ => ∫ i, φ i ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)) (β:ℝ))
    (hR : |RH| / (flowG L β * chiReal L β * cycleUnitU L β 2) +
      |RM| / (flowG L β * chiReal L β * cycleUnitU L β 2 * zetaReal L β) ≤
        B * flowLambda L β ^ c * 2) :
    let φ := clockTest (clockScale L β) z
    let X (b : ℝ) := ∫ i, φ i ∂clockMuH L b.toNNReal
    let Y (b : ℝ) := ∫ i, φ i ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    let H (b w : ℝ) := clockHTransform L b.toNNReal w
    let M (b w : ℝ) := clockMTransform L b.toNNReal w
    let lam := flowLambda L β
    HasDerivWithinAt X (2 * flowG L β * chiReal L β * X β +
      switchingFactor L β * (∫ i, clockGeneratorTest φ i ∂clockMuH L β) +
      cycleUnitU L β 3 * clockCycleSource L β φ + RH) (Ici 0) (β:ℝ) →
    HasDerivWithinAt Y (3 * flowG L β * chiReal L β * Y β +
      switchingFactor L β * (∫ i, clockGeneratorTest φ i ∂(clockMuZH L β + clockMuK L β)) +
      flowG L β * (volumeMoment L β 2).toReal * (1 + vRate L β / 3) * X β +
      cycleUnitU L β 3 * zetaReal L β * clockVolumeSource L β φ + RM) (Ici 0) (β:ℝ) →
    DifferentiableAt ℝ (fun b => H b z) (β:ℝ) ∧ DifferentiableAt ℝ (H β) z ∧
    DifferentiableAt ℝ (fun b => M b z) (β:ℝ) ∧ DifferentiableAt ℝ (M β) z ∧
    ∃ ρ₁ ρ₂ : ℝ,
      timeDeriv L (fun b => H b z) β + (1+z)*deriv (H β) z + H β z =
        2*(H β 0 - H β z)/z + clockCycleSource L β φ + ρ₁ ∧
      timeDeriv L (fun b => M b z) β + (1+z)*deriv (M β) z + 2*M β z =
        2*(M β 0 - M β z)/z + H β z + clockVolumeSource L β φ + ρ₂ ∧
      |ρ₁| ≤ (2*B+5*A+D)*(lam^c + lam*H β 0) ∧
      |ρ₂| ≤ (2*B+5*A+D)*(lam^c + lam*(H β 0+M β 0)) := by
  intro φ X Y H M lam hdH hdM
  have hU : 0 < cycleUnitU L (β:ℝ).toNNReal 2 := by simpa using hu
  have hZ : 0 < cycleUnitU L (β:ℝ).toNNReal 2 * zetaReal L (β:ℝ).toNNReal := by
    simpa using mul_pos hu hζ
  obtain ⟨dU,dZ⟩ := Auxiliary564.units hL hb hx hg 1
  have h₁ := normalize hL hb hx hg hn hz (fun b => clockMuH L b.toNNReal)
    (fun b => cycleUnitU L b.toNNReal 2) H (H_eq L) (hf.mono fun _ h => h.1)
    (fun f h => (hc f h).1) 1 (clockCycleSource L β φ) RH dU hU
    (hdH.hasDerivAt (Ici_mem_nhds hx)) (by
      dsimp only [X,φ]
      rw [cycleUnitU_succ L β 2,Real.toNNReal_coe]
      ring)
  have hχ := chiReal_pos (L := L) (β := (β:ℝ)) (by simpa using hb)
  have hm : (volumeMoment L β 2).toReal = chiReal L β * zetaReal L β := by
    rw [volumeMoment_two,zetaReal,Real.toNNReal_coe,mul_div_cancel₀ _ hχ.ne']
  have hH : H β z = X β / cycleUnitU L β 2 := by
    simpa only [H,X,φ,Real.toNNReal_coe] using H_eq L β hU z
  have h₂ := normalize hL hb hx hg hn hz (fun b => clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    (fun b => cycleUnitU L b.toNNReal 2 * zetaReal L b.toNNReal) M (M_eq L) (hf.mono fun _ h => h.2)
    (fun f h => (hc f h).2) 2 ((1+vRate L β/3)*H β z + clockVolumeSource L β φ) RM dZ hZ
    (hdM.hasDerivAt (Ici_mem_nhds hx)) (by
      dsimp only [Y,φ]
      rw [cycleUnitU_succ L β 2,Real.toNNReal_coe,hm,hH]
      field_simp
      ring)
  obtain ⟨hHt,hHz,hH',x,hx',e₁⟩ := h₁
  obtain ⟨hMt,hMz,hM',y,hy',e₂⟩ := h₂
  simp only [Nat.cast_one,Real.toNNReal_coe] at e₁ e₂
  refine ⟨hHt,hHz,hMt,hMz,residuals hA hB hD hl hrate hd hd' hj hH' hM' hx' hy' ?_ e₁ e₂⟩
  rw [abs_div,abs_div,abs_of_pos (mul_pos hg hu),abs_of_pos (mul_pos hg (mul_pos hu hζ)),
    ← mul_assoc (flowG L β * chiReal L β)]
  exact hR

end Auxiliary1215

-- The quantified scale premise retains the two named positivity and upper-bound proofs.
set_option linter.unusedVariables false in
open Auxiliary1215 in
theorem clock_stopped_scalar_transport_of_inputs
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
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
            |ρ₂| ≤ C * (lam ^ c + lam * (H β 0 + M β 0)) := by
  obtain ⟨hall,hgen⟩ := h_clock_scalar_and_volume_merger_generator
  obtain ⟨c,hc,τ₀,hτ₀,hgen⟩ := hgen δ M_B c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨A,_,hA,_,hscale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨D,hD,L₁,hscale⟩ := hscale 1
  obtain ⟨L₂,hL₂,hJ⟩ := Auxiliary755.exists_L_entryJ_le (div_pos hc₀ hD)
  refine ⟨c,hc,τ₀,hτ₀,?_⟩
  intro τe hτ hτ' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨B,hB,L₃,hgen⟩ := hgen τe hτ hτ' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨2*B+5*A+D,by positivity,max L₁ (max L₂ L₃),?_⟩
  intro L hL T hSt hstop β hb hs ht z hz hz' H M ez lam
  simp only [ge_iff_le,max_le_iff] at hL
  obtain ⟨hl₁,hl₂,hl₃⟩ := hL
  have hL1 := hL₂.trans hl₂
  obtain ⟨hx',hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 hSt.1 hb hs ht
  have hx : 0 < (β:ℝ) := lt_of_lt_of_le (by norm_num) hx'
  obtain ⟨_,_,_,_,hl,hn',hpos,hrate,hd,hd',_,hi⟩ := hscale L hl₁ T hSt.1 hstop β hb hs ht
  have hn := scale_small hc₀ hD (hJ L hl₂) hlam hn' hpos hi
  obtain ⟨hbdd,hlip⟩ := test_estimates ⟨hz,hz'⟩ hn
  obtain ⟨hg,hu,hζ,RH,RM,he,hR⟩ := hgen L hl₃ T hSt hstop β hb hs ht ez hbdd
  obtain ⟨hiH,_,hsH,hiM,_,hsM,_,_,_,_,hdH,hdM,_⟩ := he
  rw [Real.rpow_one] at hi
  have hj := Auxiliary782.inv_scale hL1 hn hi hg
  -- Use the unrestricted part also at neighbouring intensities to bound
  -- the integrals of the moving divided differences.
  have hf : ∀ᶠ b : ℝ in 𝓝 (β:ℝ), IsFiniteMeasure (clockMuH L b.toNNReal) ∧
      IsFiniteMeasure (clockMuZH L b.toNNReal + clockMuK L b.toNNReal) := by
    have hcrit : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
    filter_upwards [lt_mem_nhds hx, ENNReal.continuous_ofReal.continuousAt.eventually
      (gt_mem_nhds hcrit)] with b hp hcrit'
    obtain ⟨_,_,h,_,_,h',_⟩ := hall L hL1 b.toNNReal (Real.toNNReal_pos.mpr hp)
      hcrit' (fun _ => 1) (by simp)
    exact ⟨(integrable_const_iff_isFiniteMeasure one_ne_zero).mp h,
      (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h'⟩
  have hcont (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun i => |φ i|)) :
      ContinuousAt (fun b : ℝ => ∫ i, φ i ∂clockMuH L b.toNNReal) (β:ℝ) ∧
      ContinuousAt (fun b : ℝ => ∫ i, φ i ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)) (β:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,h',_⟩ := hall L hL1 β (NNReal.coe_pos.mp hx) hb φ hφ
    exact ⟨(h.hasDerivAt (Ici_mem_nhds hx)).continuousAt,
      (h'.hasDerivAt (Ici_mem_nhds hx)).continuousAt⟩
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hlip (by positivity))
  obtain ⟨htH,hzH,htM,hzM,hr⟩ := pointwise hL1 hb hx hg hu hζ hn ⟨hz,hz'⟩
    hA hB hD hl hrate hd hd' hj hf hcont hR' hdH hdM
  have hfin := hf.self_of_nhds
  simp only [Real.toNNReal_coe] at hfin
  obtain ⟨hfinH,hfinM⟩ := hfin
  rw [clockM_eq]
  exact ⟨htH,htM,hzH,hzM,hiH.smul_measure ENNReal.ofReal_ne_top,
    hiM.smul_measure ENNReal.ofReal_ne_top,
    (integrable_const (1:ℝ)).smul_measure ENNReal.ofReal_ne_top,
    (integrable_const (1:ℝ)).smul_measure ENNReal.ofReal_ne_top,hsH,hsM,hr⟩

end Z6
