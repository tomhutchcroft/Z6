module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Evolution.StoppedVolumeMomentFinalInductionAux
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Assembly.ChiBijection

/-!
# Eventual damped volume moments at fixed range

The theorem `eventual_damped_volume_moment_induction_of_inputs` takes two inputs: the second-stage
low moment and pair bounds, and the occupation continuation, whose last conjunct gives the late
scalar control needed by the damped slope for all orders.
-/

public section

open MeasureTheory UnitAddTorus Set Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Aux6R

open Finset Auxiliary74

private def edfr_slopeConstant (n : ℕ) (A : ℝ) : ℝ :=
  ((n : ℝ) + 1) * A + (1 + 2 * A) * n * 2^(n+1)

private theorem edfr_slope {L n : ℕ} {b : ℝ≥0} (hb : Sub L b) (ev : Evolution L)
    {e err A : ℝ} (hA : 0 < A) (he : e ≤ A) (herr : err ≤ A)
    (hmark : ∀ i j : ℕ, i < n → j ≤ 1 →
      (moment L b i j).toReal ≤ (1 + e) * z L b (i+1) + err)
    (k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) :
    timeDeriv L (fun x : ℝ => z L x.toNNReal k) b +
      (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L b - ((k : ℝ) + 1) * (1 + e)) *
        z L b k ≤ edfr_slopeConstant n A * z L b (k-1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  let F (j : ℕ) := (moment L b j (m+1-j)).toReal
  let Z := z L b (m+2)
  let Y := z L b (m+1)
  have hY : 1 ≤ Y := one_le_z hb m (by omega)
  have hY0 := zero_le_one.trans hY
  have hAY := le_mul_of_one_le_right hA.le hY
  have hp := hmark (m+1) 0 (by omega) (by decide)
  have hP : (moment L b (m+1) 0).toReal ≤ (1+e)*Z + A*Y := by linarith only [hp,herr,hAY]
  have hp0 : F 0 ≤ (1+e)*Z + A*Y := by simpa [F, moment_swap hb 0 (m+1)] using hP
  have hp1 : F (m+1) ≤ (1+e)*Z + A*Y := by simpa [F] using hP
  have hmix (j : ℕ) (hj : j ∈ range m) : F (j+1) ≤ (1 + 2*A) * Y := by
    obtain hj' := Finset.mem_range.mp hj
    have h := mixed_le hb j (m-j-1)
    rw [show j+(m-j-1)+1=m by omega, show m-j-1+1=m+1-(j+1) by omega] at h
    have hf := ev.finite b hb (m+2) (by omega) (m+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show m+1-1=m by omega, show m+2-(m+1)=1 by omega] at hf
    apply (ENNReal.toReal_mono hf.ne h).trans
    have hm := hmark m 1 (by omega) le_rfl
    change (moment L b m 1).toReal ≤ (1+e)*Y+err at hm
    linarith only [hm, herr, hAY, mul_le_mul_of_nonneg_right he hY0]
  have hsum := entryVolumeRank_binomial_forcing_upper m n hkn F (by positivity : 0 ≤ (1+2*A)*Y)
    hp0 hp1 hmix
  have hflow := ev.eqn b hb (m+2) (by omega)
  have hindex : (∑ i ∈ Finset.Icc 1 (m+2), (((m+2+1).choose i : ℕ) : ℝ) *
      (moment L b (i-1) (m+2-i)).toReal) =
      ∑ j ∈ range (m+2), (((m+3).choose (j+1) : ℕ) : ℝ)*F j := by
    refine Finset.sum_bij' (fun i _ => i-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      omega
    · intro j _
      omega
    · intro i hi
      have := Finset.mem_Icc.mp hi
      simp only [F, show i-1+1=i by omega, show m+1-(i-1)=m+2-i by omega]
  rw [hindex] at hflow
  have hny := mul_le_mul_of_nonneg_right
    (show ((m+3:ℕ):ℝ) ≤ n+1 by exact_mod_cast (by omega : m+3 ≤ n+1))
    (mul_nonneg hA.le hY0)
  change timeDeriv _ _ _ + _ * Z ≤ edfr_slopeConstant n A * Y
  change timeDeriv _ _ _ + _ * Z = _ at hflow
  unfold edfr_slopeConstant
  push_cast at hsum hflow hny ⊢
  linarith only [hsum,hflow,hny]

private theorem edfr_second {L : ℕ} {b : ℝ≥0} (hb : Sub L b) : z L b 2 = 1 := by
  have hc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hc
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hc)
  simp [z, volumeMoment_two, volumeSecondMoment_toReal_eq hb, hχ.ne', hζ.ne']

private theorem edfr_second_pair_rate {L : ℕ} {b : ℝ≥0} (hb : Sub L b) (ev : Evolution L) :
    vRate L b = 3 * ((moment L b 1 0).toReal - 1) := by
  have hc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hopen : IsOpen {x : ℝ | ENNReal.ofReal x < criticalIntensity L} :=
    isOpen_Iio.preimage ENNReal.continuous_ofReal
  have heq : (fun x : ℝ => z L x.toNNReal 2) =ᶠ[𝓝 (b : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds hc] with x hx
    exact edfr_second (b := x.toNNReal) hx
  have hz : timeDeriv L (fun x => z L x.toNNReal 2) b = 0 := by
    rw [timeDeriv, heq.derivWithin_eq_of_nhds]
    simp
  have h := ev.eqn b hb 2 (by decide)
  rw [hz, edfr_second hb] at h
  norm_num [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Nat.choose,
    moment_swap hb 0 1] at h
  linarith only [h]

private theorem edfr_rate_lower {L : ℕ} {b : ℝ≥0} (hb : Sub L b) (ev : Evolution L) :
    -3 ≤ vRate L b := by
  rw [edfr_second_pair_rate hb ev]
  linarith only [ENNReal.toReal_nonneg (a := moment L b 1 0)]

private theorem edfr_absorb {D Z Y k v e A S B : ℝ} (hk : 3 ≤ k)
    (hv : -3 ≤ v) (hZ : 0 ≤ Z) (hY : 1 ≤ Y) (hA : 0 < A) (he : e ≤ A)
    (h : D + (2*k-1+(k-1)*v-(k+1)*(1+e))*Z ≤ S*Y)
    (hB : 0 ≤ B)
    (hcase : (-(1/16) ≤ v ∧ e ≤ 1/16) ∨ Z ≤ B) :
    D + (k-2)/2*Z ≤ (S+(k+1)*(A+3)*B)*Y := by
  have hk0 : 0 ≤ k+1 := by linarith
  have hY0 := zero_le_one.trans hY
  rcases hcase with ⟨hv', he'⟩ | hz
  · have ha := mul_le_mul_of_nonneg_right (damping hk hv' he') hZ
    linarith only [h, ha, show 0 ≤ (k+1)*(A+3)*B*Y by positivity]
  · have hh : (k-2)/2 - (2*k-1+(k-1)*v-(k+1)*(1+e)) ≤ (k+1)*(A+3) := by
      linarith only [hk, mul_le_mul_of_nonneg_left hv (show 0 ≤ k-1 by linarith),
        mul_le_mul_of_nonneg_left he hk0]
    have hu := (mul_le_mul_of_nonneg_right hh hZ).trans
      (mul_le_mul_of_nonneg_left (hz.trans (le_mul_of_one_le_right hB hY)) (by positivity))
    linarith only [h, hu]

private theorem edfr_lookback_lambda_bounds {L n : ℕ} {s b : ℝ≥0} (hL : 1 ≤ L) (hb : Sub L b)
    (hd : 0 < flowLambda L b) (hsb : s ≤ b) (hs₀ : entryS0 L ≤ flowTime L s)
    (hs : flowTime L s = flowTime L b - 10 * ((n : ℝ) + 2) * Real.log (1 / flowLambda L b)) :
    Real.exp (-(flowTime L b - entryS0 L) / (10 * ((n : ℝ) + 2))) ≤ flowLambda L b ∧
      flowLambda L b ≤ 1 := by
  have hm := Auxiliary774.flowTime_le_of_le hL (NNReal.coe_nonneg s)
    (NNReal.coe_le_coe.mpr hsb) (L := L) (by simpa using hb)
  have hN : 0 < 10 * ((n : ℝ) + 2) := by positivity
  rw [Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub] at hs
  constructor
  · rw [← Real.exp_log hd, Real.exp_le_exp]
    exact (div_le_iff₀ hN).2 (by linarith only [hs₀, hs])
  · rw [← Real.log_nonpos_iff hd.le]
    by_contra! hlog
    linarith only [hm, hs, mul_pos hN hlog]

/-- Comparison with the constant equilibrium, using an integrating factor
normalized to one at the terminal time. -/
private theorem edfr_compare {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0} (ha : Sub L a)
    (hb : Sub L b) (ht : flowTime L a ≤ flowTime L b) {y : ℝ → ℝ} {r B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ x : ℝ≥0, Sub L x → flowTime L a ≤ flowTime L x →
      DifferentiableWithinAt ℝ y (Ici 0) x ∧ timeDeriv L y x + r * y x ≤ r * B) :
    y b ≤ B + Real.exp (-r * (flowTime L b - flowTime L a)) * y a := by
  have ha' : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by simpa using ha
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hab := Auxiliary774.le_of_flowTime_le hL ha' (NNReal.coe_nonneg b) ht
  let I := Set.Icc (a : ℝ) (b : ℝ)
  let w := fun x => Real.exp (r * (flowTime L x - flowTime L b))
  let f := fun x => w x * (y x - B)
  have hsub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb'
  have hy (x : ℝ) (hx : x ∈ I) :
      DifferentiableWithinAt ℝ y (Ici 0) x ∧ timeDeriv L y x + r * y x ≤ r * B := by
    let u : ℝ≥0 := ⟨x, (NNReal.coe_nonneg a).trans hx.1⟩
    have hu : Sub L u := (ENNReal.coe_le_coe.mpr (show u ≤ b from hx.2)).trans_lt hb
    exact h u hu
      (Auxiliary774.flowTime_le_of_le hL (NNReal.coe_nonneg a) hx.1 (hsub x hx))
  have hcont : ContinuousOn f I := by
    have hcy : ContinuousOn y I := fun x hx =>
      (hy x hx).1.continuousWithinAt.mono (fun _ hz => (NNReal.coe_nonneg a).trans hz.1)
    have hct : ContinuousOn (flowTime L) I := Auxiliary774.flowTime_contOn hL (NNReal.coe_nonneg a) hb'
    unfold f w
    fun_prop
  let df := fun x => w x * (flowG L x * chiReal L x) * (timeDeriv L y x + r * y x - r * B)
  have hanti : AntitoneOn f I := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc _ _) hcont
    · intro x hx
      have hxi := interior_subset hx
      have hx0 : 0 < x := (NNReal.coe_nonneg a).trans_lt (show (a : ℝ) < x from
        (show x ∈ Set.Ioo (a : ℝ) b by simpa [I] using hx).1)
      have hc := hsub x hxi
      have hg := Auxiliary774.flowG_pos' hL hx0.le hc
      have hχ := chiReal_pos hc
      have hd := (Auxiliary774.differentiableAt_flowTime hx0 hc).hasDerivAt
      rw [Auxiliary774.deriv_flowTime hx0 hc] at hd
      have hw := ((hd.sub_const (flowTime L b)).const_mul r).exp
      have hdy := ((hy x hxi).1.differentiableAt (Ici_mem_nhds hx0)).hasDerivAt
      refine ((hw.mul (hdy.sub_const B)).congr_deriv ?_).hasDerivWithinAt
      dsimp [df, w]
      rw [timeDeriv_eq y hx0.le hc, derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
      field_simp
      ring
    · intro x hx
      have hxi := interior_subset hx
      have hc := hsub x hxi
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le
          (mul_pos (Auxiliary774.flowG_pos' hL ((NNReal.coe_nonneg a).trans hxi.1) hc) (chiReal_pos hc)).le)
        (sub_nonpos.mpr (hy x hxi).2)
  have he := hanti (show (a : ℝ) ∈ I from ⟨le_rfl, hab⟩) ⟨hab, le_rfl⟩ hab
  dsimp only [f, w] at he
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at he
  rw [show -r * (flowTime L b - flowTime L a) = r * (flowTime L a - flowTime L b) by ring]
  exact sub_le_iff_le_add'.mp (he.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ hB) (Real.exp_pos _).le))

private theorem edfr_bounds {L n : ℕ} (hL : 1 ≤ L) (ev : Evolution L)
    {a : ℝ≥0} (ha : Sub L a) {D S : ℝ} (hS : 0 < S)
    (hlow : ∀ b : ℝ≥0, Sub L b → flowTime L a ≤ flowTime L b → z L b 3 ≤ D)
    (hs : ∀ b : ℝ≥0, Sub L b → flowTime L a ≤ flowTime L b →
      ∀ k : ℕ, 3 ≤ k → k ≤ n →
        timeDeriv L (fun x => z L x.toNNReal k) b + ((k : ℝ) - 2) / 2 * z L b k ≤
          S * z L b (k - 1))
    (k : ℕ) : ∃ C : ℝ, S ≤ C ∧ ∀ b : ℝ≥0, Sub L b → flowTime L a ≤ flowTime L b →
      3 ≤ k → k ≤ n →
        z L b k ≤ C + Real.exp (-(((k : ℝ) - 2) / 2) * (flowTime L b - flowTime L a)) *
          z L a k := by
  induction k with
  | zero => exact ⟨S, le_rfl, fun _ _ _ hk => by omega⟩
  | succ k ih =>
    by_cases hk : k < 3
    · refine ⟨max S D, le_max_left _ _, fun b hb ht hk' _ => ?_⟩
      obtain rfl : k = 2 := by omega
      exact (hlow b hb ht).trans ((le_max_right _ _).trans (le_add_of_nonneg_right
        (mul_nonneg (Real.exp_pos _).le (z_nonneg ha _))))
    obtain ⟨C, hC, hbound⟩ := ih
    let B := S * (C + z L a k)
    have hB : 0 ≤ B := mul_nonneg hS.le (add_nonneg (hS.le.trans hC) (z_nonneg ha _))
    refine ⟨max S B, le_max_left _ _, fun b hb ht _ hkn => ?_⟩
    let y := fun x : ℝ => z L x.toNNReal (k + 1)
    let r := (((k + 1 : ℕ) : ℝ) - 2) / 2
    have hr : 1 ≤ r := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hk
      dsimp [r]
      push_cast
      linarith
    have hyp (x : ℝ≥0) (hx : Sub L x) (htx : flowTime L a ≤ flowTime L x) :
        DifferentiableWithinAt ℝ y (Ici 0) x ∧ timeDeriv L y x + r * y x ≤ r * B := by
      refine ⟨ev.diff x hx _ (by omega), ?_⟩
      have hprev := hbound x hx htx (by omega) (by omega)
      have hexp : Real.exp (-(((k : ℝ) - 2) / 2) * (flowTime L x - flowTime L a)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : (3 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hk
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr htx)
      have hz := hprev.trans (add_le_add_right
        (mul_le_of_le_one_left (z_nonneg ha _) hexp) C)
      have hcur := hs x hx htx (k + 1) (by omega) hkn
      rw [Nat.add_sub_cancel] at hcur
      have heq : y x = z L x (k + 1) := by simp [y]
      rw [heq]
      exact hcur.trans ((mul_le_mul_of_nonneg_left hz hS.le).trans (le_mul_of_one_le_left hB hr))
    have hh := edfr_compare hL ha hb ht hB hyp
    simp only [y, Real.toNNReal_coe] at hh
    exact hh.trans (add_le_add_left (le_max_right S B) _)

private theorem edfr_tree_bound {L k : ℕ} {b : ℝ≥0} (hb : Sub L b) (hk : 1 ≤ k)
    {ρ : ℝ} (hρ : 0 < ρ) (hv : ρ ≤ flowV L b) :
    z L b k ≤ (Nat.doubleFactorial (2 * k - 3) : ℝ) / ρ ^ (k - 1) := by
  have hc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hc
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hc)
  have htree := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne)) (volumeMoment_le_tree L b hk)
  let D : ℝ := Nat.doubleFactorial (2 * k - 3)
  have hm : (volumeMoment L b k).toReal ≤ D * chiReal L b ^ (2 * k - 1) := by
    simpa only [D, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      chiReal_coe] using htree
  have hscale : ρ * chiReal L b ^ 2 ≤ zetaReal L b := (le_div_iff₀ (by positivity)).mp hv
  unfold z
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  calc
    _ ≤ D * chiReal L b ^ (2 * k - 1) * ρ ^ (k - 1) := by gcongr
    _ = D * (chiReal L b * (ρ * chiReal L b ^ 2) ^ (k - 1)) := by
      rw [show 2 * k - 1 = 2 * (k-1) + 1 by omega, pow_succ, mul_pow, ← pow_mul]
      ring
    _ ≤ _ := by change _ ≤ D * _; gcongr

/-- Once the third moment is bounded, it suffices to control the scalar errors
at times when the tree bound and the low-order estimates do not already apply. -/
private theorem edfr_tail_estimate {L n : ℕ} (hL : 1 ≤ L) (ev : Evolution L)
    {a : ℝ≥0} (ha : Sub L a) (ha0 : 0 < flowTime L a)
    {A η ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ)
    (hsmall : ∀ d ∈ Set.Ioc 0 η, A * d ^ (1/5:ℝ) ≤ 1/16)
    (hstage : ∀ b : ℝ≥0, Sub L b → flowTime L a ≤ flowTime L b →
      (∀ k : ℕ, 3 ≤ k → k ≤ 6 → z L b k ≤ A) ∧ flowLambda L b ≤ 1 ∧
        ∀ i j : ℕ, i ≤ n → j ≤ 1 → moment L b i j ≤
          ENNReal.ofReal ((1 + A * flowLambda L b ^ (1/5:ℝ)) * z L b (i + 1) +
            A * flowLambda L b))
    (hcrit : 7 ≤ n + 1 → ∀ b : ℝ≥0, Sub L b → flowTime L a ≤ flowTime L b →
      flowV L b < ρ → flowLambda L b ≤ η ∧ -(1/16) ≤ vRate L b) :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      (∀ b : ℝ≥0, Sub L b → flowTime L a ≤ flowTime L b →
        ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
          volumeMoment L b k < ⊤ ∧
          DifferentiableWithinAt ℝ (fun x : ℝ => z L x.toNNReal k) (Set.Ici 0) b ∧
          timeDeriv L (fun x : ℝ => z L x.toNNReal k) b + ((k : ℝ) - 2) / 2 * z L b k ≤
            C k * z L b (k - 1)) ∧
      ∀ b : ℝ≥0, Sub L b → flowTime L a ≤ flowTime L b →
        ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
          z L b k ≤ C k + Real.exp (-(((k : ℝ) - 2) / 2) * (flowTime L b - flowTime L a)) *
            z L a k := by
  let W (k : ℕ) := (Nat.doubleFactorial (2 * k - 3) : ℝ) / ρ ^ (k - 1)
  let B := A + ∑ i ∈ range (n + 2), W i
  have hW (k) : 0 ≤ W k := by unfold W; positivity
  have hAB : A ≤ B := le_add_of_nonneg_right (sum_nonneg fun i _ => hW i)
  have hB := hA.trans_le hAB
  let S := edfr_slopeConstant (n + 1) A + (((n + 1 : ℕ) : ℝ) + 1) * (A + 3) * B
  have hS : 0 < S := by unfold S edfr_slopeConstant; positivity
  have hs (b : ℝ≥0) (hb : Sub L b) (hab : flowTime L a ≤ flowTime L b)
      (k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n + 1) :
      timeDeriv L (fun u => z L u.toNNReal k) b + ((k : ℝ) - 2) / 2 * z L b k ≤
        S * z L b (k - 1) := by
    have hb0 : 0 < (b : ℝ) := by
      by_contra! hn
      have hz := le_antisymm hn (NNReal.coe_nonneg _)
      rw [hz, Auxiliary774.flowTime_zero] at hab
      exact ha0.not_ge hab
    have hd := flowLambda_pos hL hb0 (L := L) (by simpa using hb)
    obtain ⟨hlow, hd1, hm⟩ := hstage b hb hab
    have hpow := Real.rpow_le_one hd.le hd1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have he := mul_le_of_le_one_right hA.le hpow
    have hraw := edfr_slope hb ev hA he (mul_le_of_le_one_right hA.le hd1)
      (n := n + 1) (fun i j hi hj => by
        have hz := z_nonneg hb (i + 1)
        have hpos : 0 ≤ (1 + A * flowLambda L b ^ (1 / 5 : ℝ)) * z L b (i + 1) +
            A * flowLambda L b := by positivity
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm i j (by omega) hj)).trans_eq
          (ENNReal.toReal_ofReal hpos)) k hk hkn
    have hY : 1 ≤ z L b (k - 1) := by
      rw [show k - 1 = k - 2 + 1 by omega]
      exact one_le_z hb _ (by omega)
    refine (edfr_absorb (by exact_mod_cast hk) (edfr_rate_lower hb ev) (z_nonneg hb k) hY hA he hraw
      hB.le ?_).trans (mul_le_mul_of_nonneg_right ?_ (z_nonneg hb _))
    · by_cases h₆ : k ≤ 6
      · exact Or.inr ((hlow k hk h₆).trans hAB)
      rcases le_or_gt ρ (flowV L b) with hv | hv
      · right
        have hwb : W k ≤ ∑ i ∈ range (n+2), W i :=
          single_le_sum (fun i _ => hW i) (mem_range.mpr (by omega))
        exact (edfr_tree_bound hb (by omega : 1 ≤ k) hρ hv).trans
          (hwb.trans (le_add_of_nonneg_left hA.le))
      obtain ⟨hdη, hv'⟩ := hcrit (by omega) b hb hab hv
      exact Or.inl ⟨hv', hsmall _ ⟨hd, hdη⟩⟩
    · unfold S
      gcongr
  have hlow (b : ℝ≥0) (hb : Sub L b) (hab : flowTime L a ≤ flowTime L b) :
      z L b 3 ≤ A := (hstage b hb hab).1 3 le_rfl (by decide)
  choose C hC hbound using edfr_bounds hL ev ha hS hlow hs
  refine ⟨C, fun k => hS.trans_le (hC k), ?_, fun b hb ht k hk hn => hbound k b hb ht hk hn⟩
  intro b hb ht k hk hn
  exact ⟨volumeMoment_lt_top hb _, ev.diff b hb k (by omega),
    (hs b hb ht k hk hn).trans (mul_le_mul_of_nonneg_right (hC k) (z_nonneg hb _))⟩

private theorem edfr_evolution {L : ℕ} (hL : 1 ≤ L) : Evolution L :=
  ⟨fun _ hx k hk => (normalized_volume_moment_evolution hL hx k hk).1,
    fun _ hx k hk => (normalized_volume_moment_evolution hL hx k hk).2.1,
    fun _ hx k hk => (normalized_volume_moment_evolution hL hx k hk).2.2⟩

/-- The control `hlim` is derived from the occupation continuation. -/
private theorem edfr_of_late_control
    (hlim : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ ε > (0 : ℝ), ∃ t : ℝ, ∃ ρ > (0 : ℝ),
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → t ≤ flowTime L b →
        flowV L b < ρ → flowLambda L b ≤ ε ∧ -(1 / 16) ≤ vRate L b)
    (h_eventual_low_volume_moments_and_pair_bounds :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₂ : ℝ, ∃ C > (0 : ℝ),
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₂ ≤ flowTime L βt →
        let Site := Fin 6 → ℤ
        let z (k : ℕ) := (volumeMoment L βt k).toReal / (chiReal L βt * zetaReal L βt ^ (k - 1))
        let d := flowLambda L βt
        let h := 10 * ((n : ℝ) + 2) * Real.log (1 / d)
        (∀ k : ℕ, 3 ≤ k → k ≤ 6 → volumeMoment L βt k < ⊤ ∧ z k ≤ C) ∧
        ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - h ∧ 0 < flowG L βs ∧
          let G := flowG L βs
          let U₁ (A : Finset Site) :=
            susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞) *
              ENNReal.ofReal (zetaReal L βt)) *
              ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a : Set Site).encard : ℝ≥0∞)) ^ 2
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))
          let E (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) :=
            rootBracket L b (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
              ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
          let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
          (∀ A : Finset Site, A.Nonempty → U₁ A < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤) ∧
          eLpNorm (fun q => finLift (fun A => (U₁ A).toReal - 1) q.1) 1 (rootedLaw L βs) ≤
            ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1 + h) * Real.sqrt d) ∧
          eLpNorm (fun q => finLift (fun A => (seedSpatialMoment L βs βt 0 A).toReal - 1) q.1)
            1 (rootedLaw L βs) ≤ ENNReal.ofReal (C * (1 + h) * Real.sqrt d) ∧
          E βs (fun A _ => finLift
            (fun F => if 2 < attachRate L βs 1 F then 1 else 0) A) ≤ 2 * eta1 L βs ∧
          ∀ i j : ℕ, i ≤ n → j ≤ 1 →
            let m := E βt (fun A B => ENNReal.ofReal (normalizedVolume L βt A) ^ i *
              ENNReal.ofReal (normalizedVolume L βt B) ^ j)
            m ≤ ENNReal.ofReal ((1 + C * err) * z (i + 1) + C * d) ∧
            m ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * z (i + 1) + C * d))
    :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₃ : ℝ, ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      let z (b : ℝ≥0) (k : ℕ) :=
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₃ ≤ flowTime L βt →
        ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
          volumeMoment L βt k < ⊤ ∧
          DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) βt ∧
          timeDeriv L (fun b : ℝ => z b.toNNReal k) βt + ((k : ℝ) - 2) / 2 * z βt k ≤
            C k * z βt (k - 1)) ∧
      ∃ β₃ : ℝ≥0, (β₃ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₃ = t₃ ∧
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₃ ≤ flowTime L βt →
          ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
            z βt k ≤ C k + Real.exp (-(((k : ℝ) - 2) / 2) * (flowTime L βt - t₃)) * z β₃ k := by
  obtain ⟨L₁, htail⟩ := hlim
  obtain ⟨L₂, hpair⟩ := h_eventual_low_volume_moments_and_pair_bounds
  refine ⟨max 1 (max L₁ L₂), ?_⟩
  intro L hL n
  have hL1 : 1 ≤ L := by omega
  have ev : Evolution L := edfr_evolution hL1
  obtain ⟨t₂, A, hA, hstage⟩ := hpair L (by omega) n
  obtain ⟨η, hη, hsmall0⟩ := tolerance A
  have hsmall : ∀ d ∈ Set.Ioc 0 η, A * d ^ (1/5:ℝ) ≤ 1/16 := fun d hd => (hsmall0 d hd).1
  obtain ⟨t, ρ, hρ, ht⟩ := htail L (by omega) η hη
  let t₃ := max 1 (max t₂ t)
  have ht₃ : 0 < t₃ := zero_lt_one.trans_le (le_max_left _ _)
  have hrange := (chi_bijection hL1).2.2
  obtain ⟨x, ⟨hx, hxc⟩, hxt⟩ := Set.mem_image _ _ _ |>.mp
    (hrange.symm ▸ (show t₃ ∈ Set.Ici (0 : ℝ) from ht₃.le))
  let a : ℝ≥0 := ⟨x, hx⟩
  have ha : Sub L a := by
    change ENNReal.ofReal (a : ℝ) < criticalIntensity L at hxc
    rwa [ENNReal.ofReal_coe_nnreal] at hxc
  have hat : flowTime L a = t₃ := hxt
  have h₂ : t₂ ≤ flowTime L a := hat.symm ▸
    ((le_max_left t₂ t).trans (le_max_right 1 _))
  have h₁ : t ≤ flowTime L a := hat.symm ▸
    ((le_max_right t₂ t).trans (le_max_right 1 _))
  obtain ⟨C, hC, hs, hbound⟩ := edfr_tail_estimate (n := n) hL1 ev ha
      (hat.symm ▸ ht₃) hA hρ hsmall (fun b hb hab => by
        obtain ⟨hlow, s, hsb, hs₀, hs, -, -, -, -, -, hm⟩ := hstage b hb (h₂.trans hab)
        have hb0 : 0 < (b : ℝ) := by
          by_contra! hn
          have hz := le_antisymm hn (NNReal.coe_nonneg _)
          rw [hz, Auxiliary774.flowTime_zero, hat] at hab
          exact ht₃.not_ge hab
        have hd := flowLambda_pos hL1 hb0 (L := L) (by simpa using hb)
        exact ⟨fun k hk hk' => (hlow k hk hk').2, (edfr_lookback_lambda_bounds hL1 hb hd hsb hs₀ hs).2,
          fun i j hi hj => (hm i j hi hj).2⟩)
      (fun _ b hb hab => ht b hb (h₁.trans hab))
  exact ⟨flowTime L a, C, hC, hs, a, ha, rfl, hbound⟩

/-- Only the zero-radius instance is needed. -/
private theorem edfr_scalar_from_continuation
    (h_occupation_continuation_and_operator_limit : ∀
    (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar)
    (δe : ℝ) (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ T ≥ entryS0 L,
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L) T →
          flowB L β ≤ M / 2 ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
      ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
          ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
            F22.operatorProfileError L β θ < ENNReal.ofReal ε') :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ ε > (0 : ℝ), ∃ t : ℝ, ∃ ρ > (0 : ℝ),
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → t ≤ flowTime L b →
        flowV L b < ρ → flowLambda L b ≤ ε ∧ -(1 / 16) ≤ vRate L b := by
  obtain ⟨_, _, _, _, _, -, -, -, -, _, _, h₁⟩ :=
    h_occupation_continuation_and_operator_limit 1e-8 2 (by norm_num) le_rfl (by norm_num)
      1e-10 (by norm_num) (by norm_num) 0
  obtain ⟨_, -, -, -, _, _, -, -, h₂⟩ :=
    h₁ 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r, a, s, c, -, -, -, -, h₃⟩ := h₂ 0 0 0 0 1 le_rfl 0 le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, _, -, L₀, -, H⟩ :=
    h₃ r a s c le_rfl le_rfl le_rfl le_rfl
  refine ⟨L₀, fun L hL ε hε => ?_⟩
  obtain ⟨t, -, ht⟩ := (H L hL).2.2.2 0 le_rfl (min ε (1 / 16))
    (lt_min hε (by norm_num))
  refine ⟨t, 1, one_pos, fun b hb htb _ => ?_⟩
  have he := (ht b hb htb).1
  obtain ⟨h₄, h₅⟩ := lt_min_iff.mp he
  constructor
  · linarith only [h₄, le_abs_self (flowLambda L b), abs_nonneg (uRate L b), abs_nonneg (vRate L b)]
  · linarith only [h₅, neg_le_abs (vRate L b), abs_nonneg (flowLambda L b), abs_nonneg (uRate L b)]

end Aux6R

open Aux6R in
set_option linter.unusedVariables false in
/-- sec:occupation#continuation-consequences -/
theorem eventual_damped_volume_moment_induction_of_inputs
    (h_eventual_low_volume_moments_and_pair_bounds :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₂ : ℝ, ∃ C > (0 : ℝ),
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₂ ≤ flowTime L βt →
        let Site := Fin 6 → ℤ
        let z (k : ℕ) := (volumeMoment L βt k).toReal / (chiReal L βt * zetaReal L βt ^ (k - 1))
        let d := flowLambda L βt
        let h := 10 * ((n : ℝ) + 2) * Real.log (1 / d)
        (∀ k : ℕ, 3 ≤ k → k ≤ 6 → volumeMoment L βt k < ⊤ ∧ z k ≤ C) ∧
        ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - h ∧ 0 < flowG L βs ∧
          let G := flowG L βs
          let U₁ (A : Finset Site) :=
            susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞) *
              ENNReal.ofReal (zetaReal L βt)) *
              ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a : Set Site).encard : ℝ≥0∞)) ^ 2
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))
          let E (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) :=
            rootBracket L b (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
              ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
          let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
          (∀ A : Finset Site, A.Nonempty → U₁ A < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤) ∧
          eLpNorm (fun q => finLift (fun A => (U₁ A).toReal - 1) q.1) 1 (rootedLaw L βs) ≤
            ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1 + h) * Real.sqrt d) ∧
          eLpNorm (fun q => finLift (fun A => (seedSpatialMoment L βs βt 0 A).toReal - 1) q.1)
            1 (rootedLaw L βs) ≤ ENNReal.ofReal (C * (1 + h) * Real.sqrt d) ∧
          E βs (fun A _ => finLift
            (fun F => if 2 < attachRate L βs 1 F then 1 else 0) A) ≤ 2 * eta1 L βs ∧
          ∀ i j : ℕ, i ≤ n → j ≤ 1 →
            let m := E βt (fun A B => ENNReal.ofReal (normalizedVolume L βt A) ^ i *
              ENNReal.ofReal (normalizedVolume L βt B) ^ j)
            m ≤ ENNReal.ofReal ((1 + C * err) * z (i + 1) + C * d) ∧
            m ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * z (i + 1) + C * d))
    (h_occupation_continuation_and_operator_limit : ∀
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ T ≥ entryS0 L,
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L) T →
          flowB L β ≤ M / 2 ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
      ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
          ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
            F22.operatorProfileError L β θ < ENNReal.ofReal ε') :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₃ : ℝ, ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      let z (b : ℝ≥0) (k : ℕ) :=
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₃ ≤ flowTime L βt →
        ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
          volumeMoment L βt k < ⊤ ∧
          DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) βt ∧
          timeDeriv L (fun b : ℝ => z b.toNNReal k) βt + ((k : ℝ) - 2) / 2 * z βt k ≤
            C k * z βt (k - 1)) ∧
      ∃ β₃ : ℝ≥0, (β₃ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₃ = t₃ ∧
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₃ ≤ flowTime L βt →
          ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
            z βt k ≤ C k + Real.exp (-(((k : ℝ) - 2) / 2) * (flowTime L βt - t₃)) * z β₃ k :=
  edfr_of_late_control
    (edfr_scalar_from_continuation h_occupation_continuation_and_operator_limit)
    h_eventual_low_volume_moments_and_pair_bounds

end Z6
