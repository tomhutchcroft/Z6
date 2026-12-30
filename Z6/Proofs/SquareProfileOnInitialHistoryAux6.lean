module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.SquareProfileOnInitialHistoryAux
import Z6.Proofs.SquareProfileOnInitialHistoryAux2
import Z6.Proofs.SquareProfileOnInitialHistoryAux3
import Z6.Proofs.SquareProfileOnInitialHistoryAux4
import Z6.Proofs.SquareProfileOnInitialHistoryAux5

/-!
# Tail estimate on a window

The window version of the tail bound.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2980

theorem real_mem_window {β₀ β : ℝ≥0} {x : ℝ} (hx : x ∈ Icc (β₀ : ℝ) β) :
    ∃ y : ℝ≥0, y ∈ Icc β₀ β ∧ (y : ℝ) = x := by
  have h0 : 0 ≤ x := (NNReal.coe_nonneg β₀).trans hx.1
  refine ⟨x.toNNReal, ⟨?_, ?_⟩, Real.coe_toNNReal _ h0⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact hx.1
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact hx.2

theorem psi_sq_le {L : ℕ} {b : ℝ≥0} {k : UnitAddTorus (Fin 6)}
    (hk : 20 ≤ torusFreqNorm k * corrLength L b) :
    F22.psiAtFrequency L b k ^ 2 ≤ 1 / 1000 := by
  let x := torusFreqNorm k * corrLength L b
  have hnorm : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ =
      ‖x‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 x
  change 20 ≤ x at hk
  unfold F22.psiAtFrequency profilePsi
  rw [hnorm, Real.norm_eq_abs, sq_abs]
  refine (pow_le_pow_left₀ (by positivity) (b := (1 / 34 : ℝ)) ?_ 2).trans (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem mul_log_le_one {j : ℝ} (hj0 : 0 < j) (hj1 : j < 1) : j * Real.log (1 / j) ≤ 1 := by
  have hv := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / j)) hj0.le
  have he : j * (1 / j - 1) = 1 - j := by field_simp
  linarith

theorem time_mono_nn {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    flowTime L a ≤ flowTime L b := by
  have ha : (a : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hab) hb
  have ha' : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by simpa using ha
  unfold flowTime
  exact Real.log_le_log (chiReal_pos ha') (by
    simp only [chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne (susceptibility_mono L hab))

theorem corr6 (L : ℕ) (b : ℝ≥0) : corrLength L b ^ 6 = xiSqReal L b ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, corrLength_sq]

/-- The tail of the fourth moment of the transform over a window. -/
theorem tail_part
    (h_bounded_marks_boundary_pairing : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
    (_hfCov : IsCovariant θ f) (_hgCov : IsCovariant θ g)
    (_hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
    (_hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G),
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let delta := contactOperator L β (contactOperator L β g) - B g
    (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
      markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) * g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
    Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G)
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    {L : ℕ} (hL : 1 ≤ L) {β₀ β : ℝ≥0} (hββ : β₀ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {H j K : ℝ} (hH : 1 ≤ H) (hj0 : 0 < j) (hj1 : j < 1) (hK : 1 ≤ K)
    (htime : flowTime L β - flowTime L β₀ = K * Real.log (1 / j))
    (hsmall : H * j ^ (1 / 288 : ℝ) ≤ 1 / 200)
    (hlam : ∀ b ∈ Icc β₀ β, j / H ≤ flowLambda L b)
    (hG : ∀ b ∈ Icc β₀ β, H⁻¹ ≤ flowG L b)
    (hu : ∀ b ∈ Icc β₀ β, |uRate L b| ≤ H * j)
    (hbd : ∀ b ∈ Icc β₀ β, boundaryMass L b ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)))
    (hphi : ∀ b ∈ Icc β₀ β,
      (∫⁻ k, ENNReal.ofReal (phi L b k ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal H)
    (herr : ∀ b ∈ Icc β₀ β, ∀ k, torusFreqNorm k * corrLength L b ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
      F22.clusterOperatorNorm L b k (fun f => markedBlock L b (fun _ _ _ _ => 1) f -
        (F22.psiAtFrequency L b k ^ 2) • markProjection L b k f) ≤
          ENNReal.ofReal (H * j ^ (1 / 288 : ℝ)))
    (hhigh : ∀ b ∈ Icc β₀ β, ∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L b →
      F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤
        ENNReal.ofReal (H * j ^ (1 / 288 : ℝ)))
    (hin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b ∧
      DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
      ∀ z, DifferentiableWithinAt ℝ (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ∧
        derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ≤
          (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L (b : ℝ).toNNReal w).toReal) ⋆ᵣ₊
            fun w => (twoPoint L (b : ℝ).toNNReal w).toReal)) z)
    {h : ℝ} (hh0 : 0 < h) (hhK : h ≤ K * Real.log (1 / j)) :
    (∫⁻ k in {k | 20 * Real.exp ((1 + 3 * H * j) * h / 2) ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal ((H + 32 * H * Real.exp (3 * H * K) * (1 + 100 * H ^ 2)) *
        (Real.exp (-h / 3 + 3 * H * j * h) + Real.exp (-(K * Real.log (1 / j))) +
          j ^ (1 / 8 : ℝ))) := by
  have hH0 : 0 < H := by linarith
  have hbc (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have hpos (b : ℝ≥0) (hb : b ∈ Icc β₀ β) : 0 < b ∧ 0 < xiSqReal L b :=
    Auxiliary447.positive_of_lambda ((div_pos hj0 hH0).trans_le (hlam b hb))
  have hbpos (b : ℝ≥0) (hb : b ∈ Icc β₀ β) : 0 < (b : ℝ) := NNReal.coe_pos.mpr (hpos b hb).1
  have hβ₀pos : 0 < (β₀ : ℝ) := hbpos β₀ ⟨le_rfl, hββ⟩
  have hlogj : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj0]; linarith)
  have hKlog : 0 ≤ K * Real.log (1 / j) := by
    have := htime
    have h1 : flowTime L β₀ ≤ flowTime L β := time_mono_nn hββ hβ
    linarith
  have hcontT : ContinuousOn (flowTime L) (Icc (β₀ : ℝ) β) := by
    intro z hz
    have hzpos : 0 < z := hβ₀pos.trans_le hz.1
    have hzc : ENNReal.ofReal z < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hz.2).trans_lt (by simpa using hβ)
    exact ((Auxiliary269.analyticOnNhd_chiReal L z ⟨hzpos, hzc⟩).continuousAt.log
      (chiReal_pos hzc).ne').continuousWithinAt
  obtain ⟨xs, hxs, hxsT⟩ := intermediate_value_Icc (NNReal.coe_le_coe.mpr hββ) hcontT
    (show flowTime L β - h ∈ Icc (flowTime L β₀) (flowTime L β) from
      ⟨by linarith, by linarith⟩)
  obtain ⟨βs, hβs, hβsx⟩ := real_mem_window hxs
  have hβsT : flowTime L βs = flowTime L β - h := by rw [hβsx]; exact hxsT
  have hsβ : βs ≤ β := hβs.2
  have hGR (b : ℝ≥0) (hb : b ∈ Icc β₀ β) : ∀ x ∈ Icc (b : ℝ) β, 0 < flowG L x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := real_mem_window (x := x)
      ⟨(NNReal.coe_le_coe.mpr hb.1).trans hx.1, hx.2⟩
    exact (inv_pos.mpr hH0).trans_le (hG y hy)
  have huR (b : ℝ≥0) (hb : b ∈ Icc β₀ β) : ∀ x ∈ Icc (b : ℝ) β, |uRate L x| ≤ H * j := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := real_mem_window (x := x)
      ⟨(NNReal.coe_le_coe.mpr hb.1).trans hx.1, hx.2⟩
    exact hu y hy
  have hxi (b : ℝ≥0) (hb : b ∈ Icc β₀ β) : corrLength L β ≤
      Real.exp ((1 + H * j) * (flowTime L β - flowTime L b) / 2) * corrLength L b :=
    xi_compare hL hb.2 (hbpos b hb) hβ (hGR b hb) (huR b hb)
  have hHj : 0 ≤ H * j := by positivity
  -- the frequency set stays outside the ball of radius 20 along the window
  have hS : ∀ k ∈ {k : UnitAddTorus (Fin 6) | 20 * Real.exp ((1 + 3 * H * j) * h / 2) ≤
      torusFreqNorm k * corrLength L β}, ∀ b ∈ Icc βs β, 20 ≤ torusFreqNorm k * corrLength L b := by
    intro k hk b hb
    have hbw : b ∈ Icc β₀ β := ⟨hβs.1.trans hb.1, hb.2⟩
    have hk0 : 0 ≤ torusFreqNorm k := by unfold torusFreqNorm; positivity
    have htb : flowTime L βs ≤ flowTime L b := time_mono_nn hb.1 (hbc b hb.2)
    have hΔ : flowTime L β - flowTime L b ≤ h := by linarith
    have hΔ0 : 0 ≤ flowTime L β - flowTime L b := sub_nonneg.mpr (time_mono_nn hb.2 hβ)
    have hE : (1 + H * j) * (flowTime L β - flowTime L b) / 2 ≤ (1 + 3 * H * j) * h / 2 := by
      have h1 : (1 + H * j) * (flowTime L β - flowTime L b) ≤ (1 + H * j) * h :=
        mul_le_mul_of_nonneg_left hΔ (by linarith)
      have h2 : (1 + H * j) * h ≤ (1 + 3 * H * j) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh0.le
      linarith
    have hx := hxi b hbw
    have hmul := mul_le_mul_of_nonneg_left hx hk0
    have hchain : 20 * Real.exp ((1 + 3 * H * j) * h / 2) ≤
        Real.exp ((1 + H * j) * (flowTime L β - flowTime L b) / 2) *
          (torusFreqNorm k * corrLength L b) := by
      calc _ ≤ torusFreqNorm k * corrLength L β := hk
        _ ≤ _ := hmul
        _ = _ := by ring
    have hexp := Real.exp_le_exp.mpr hE
    have h20 : 20 * Real.exp ((1 + H * j) * (flowTime L β - flowTime L b) / 2) ≤
        Real.exp ((1 + H * j) * (flowTime L β - flowTime L b) / 2) *
          (torusFreqNorm k * corrLength L b) :=
      le_trans (mul_le_mul_of_nonneg_left hexp (by norm_num)) hchain
    have hep := Real.exp_pos ((1 + H * j) * (flowTime L β - flowTime L b) / 2)
    nlinarith
  have hop : ∀ b ∈ Icc βs β, ∀ k, 20 ≤ torusFreqNorm k * corrLength L b →
      F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤ 1 / 100 := by
    intro b hb k hk
    have hbw : b ∈ Icc β₀ β := ⟨hβs.1.trans hb.1, hb.2⟩
    have hsm' : ENNReal.ofReal (H * j ^ (1 / 288 : ℝ)) ≤ ENNReal.ofReal (1 / 200) :=
      ENNReal.ofReal_le_ofReal hsmall
    have h200 : ENNReal.ofReal (1 / 200) ≤ 1 / 100 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num
    rcases le_or_gt (torusFreqNorm k * corrLength L b) (2 * j ^ (-(1 / 128 : ℝ))) with hlow | hhi
    · exact op_block_le hL (hbc b hb.2) k (psi_sq_le hk) ((herr b hbw k hlow).trans hsm')
    · have hjp : 0 < j ^ (-(1 / 128 : ℝ)) := Real.rpow_pos_of_pos hj0 _
      exact ((hhigh b hbw k (by linarith)).trans hsm').trans h200
  have hε' : ∀ b ∈ Icc βs β, (boundaryMass L b).toReal ≤ H * j ^ (3 / 5 : ℝ) := fun b hb =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hbd b ⟨hβs.1.trans hb.1, hb.2⟩)
  have hint (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) :=
    ((Auxiliary215.continuous_phi hb).pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQb (b : ℝ≥0) (hbw : b ∈ Icc β₀ β) : Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
      ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ H := by
    refine ⟨hint b (hbc b hbw.2), ?_⟩
    have h1 := hphi b hbw
    rw [← ofReal_integral_eq_lintegral_ofReal (hint b (hbc b hbw.2))
      (Eventually.of_forall fun _ => by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hH0.le).mp h1
  have hsβ' : βs ∈ Icc β₀ β := hβs
  have hξs : corrLength L β ≤ Real.exp ((1 + H * j) * h / 2) * corrLength L βs := by
    have h1 := hxi βs hβs
    have e : flowTime L β - flowTime L βs = h := by linarith
    rwa [e] at h1
  have htw := tail_window h_bounded_marks_boundary_pairing h_fourier_attachment_second_evolution
    hL hsβ hβ (hbpos βs hβs) (h := h) (h' := (1 + H * j) * h) (Q := H)
    (ε := H * j ^ (3 / 5 : ℝ)) (R := 20) (by linarith) (by positivity) (hQb βs hβs) hξs hS hop hε'
  have hA1 : 1 ≤ Real.exp (3 * H * K) := Real.one_le_exp (by positivity)
  have hGmin : ∀ x ∈ Icc (β₀ : ℝ) β, H⁻¹ ≤ flowG L x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := real_mem_window hx
    exact hG y hy
  have hamax : ∀ x ∈ Icc (β₀ : ℝ) β, chiReal L x ^ 3 / xiSqReal L x ^ 3 ≤
      Real.exp (3 * H * K) * (chiReal L β ^ 3 / xiSqReal L β ^ 3) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := real_mem_window hx
    have hr := a_ratio_bound hL hy.2 (hbpos y hy) hβ (B := H * j) (hGR y hy) (huR y hy)
    rw [corr6, corr6] at hr
    refine hr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (div_nonneg (pow_nonneg (chiReal_pos (by simpa using hβ)).le 3)
        (pow_nonneg (xiSqReal_nonneg L β) 3)))
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hy' : ENNReal.ofReal (y : ℝ) < criticalIntensity L := by simpa using hbc y hy.2
    have hχy := chiReal_pos hy'
    have hχβ := chiReal_pos hβ'
    have e : Real.log (chiReal L y / chiReal L β) = flowTime L y - flowTime L β := by
      unfold flowTime
      rw [Real.log_div hχy.ne' hχβ.ne']
    have t1 : flowTime L β₀ ≤ flowTime L y := time_mono_nn hy.1 (hbc y hy.2)
    have t2 : flowTime L y ≤ flowTime L β := time_mono_nn hy.2 hβ
    have habs : |Real.log (chiReal L y / chiReal L β)| ≤ K * Real.log (1 / j) := by
      rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hjl := mul_log_le_one hj0 hj1
    calc 3 * (H * j) * |Real.log (chiReal L y / chiReal L β)|
        ≤ 3 * (H * j) * (K * Real.log (1 / j)) := by gcongr
      _ = 3 * H * K * (j * Real.log (1 / j)) := by ring
      _ ≤ 3 * H * K * 1 := by gcongr
      _ = 3 * H * K := by ring
  have hsub := sublevel_window hL hββ hβ hβ₀pos H (Real.exp (3 * H * K)) H⁻¹ hH0 hA1
    (inv_pos.mpr hH0) hGmin hamax hin (fun b _ h1 h2 => hQb b ⟨h1, h2⟩)
    (m := 100 * (H * j ^ (3 / 5 : ℝ))) (by positivity)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ₀' : ENNReal.ofReal (β₀ : ℝ) < criticalIntensity L := by simpa using hbc β₀ hββ
  have hχrat : chiReal L β₀ / chiReal L β = Real.exp (-(K * Real.log (1 / j))) := by
    rw [← exp_flowTime hβ', ← exp_flowTime hβ₀', ← Real.exp_sub]
    congr 1
    linarith
  refine htw.trans ((add_le_add le_rfl hsub).trans ?_)
  have hp : 0 ≤ j ^ (1 / 8 : ℝ) := by positivity
  have hp' : j ^ (3 / 5 : ℝ) ≤ j ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj0 hj1.le (by norm_num)
  have e1 : 3 * ((1 + H * j) * h) - 10 / 3 * h = -h / 3 + 3 * H * j * h := by ring
  rw [hχrat, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [e1]
  set e1v := Real.exp (-h / 3 + 3 * H * j * h)
  set e2v := Real.exp (-(K * Real.log (1 / j)))
  set A := Real.exp (3 * H * K)
  have he1 : 0 ≤ e1v := (Real.exp_pos _).le
  have he2 : 0 ≤ e2v := (Real.exp_pos _).le
  have hc : 0 ≤ 32 * H * A := by positivity
  have hmain : 100 * (H * j ^ (3 / 5 : ℝ)) / H⁻¹ ≤ 100 * H ^ 2 * j ^ (1 / 8 : ℝ) := by
    rw [div_inv_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ 100 * H ^ 2)]
  have hb := mul_le_mul_of_nonneg_left (add_le_add_left hmain e2v) hc
  nlinarith [mul_nonneg hc he1, mul_nonneg hc he2, mul_nonneg hc hp, mul_nonneg hH0.le he2,
    mul_nonneg hH0.le hp, mul_nonneg (mul_nonneg hc (by positivity : (0:ℝ) ≤ 100 * H ^ 2)) he1,
    mul_nonneg (mul_nonneg hc (by positivity : (0:ℝ) ≤ 100 * H ^ 2)) he2,
    mul_nonneg (mul_nonneg hc (by positivity : (0:ℝ) ≤ 100 * H ^ 2)) hp]

end Auxiliary2980
end Z6
