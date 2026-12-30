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
import Z6.Proofs.SquareDiagramProfileRateAux
import Z6.Proofs.SquareProfileOnInitialHistoryAux
import Z6.Proofs.SquareProfileOnInitialHistoryAux5
import Z6.Proofs.SquareProfileOnInitialHistoryAux6
import Z6.Proofs.SquareProfileOnInitialHistoryAux7

/-!
# The three window estimates

The profile on the ball, the tail outside it, and the comparison of the torus integral with its
Euclidean profile.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2980

theorem main_window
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
    {H j K Cs Cf : ℝ} (hH : 1 ≤ H) (hj0 : 0 < j) (hj1 : j < 1) (hK : 1 ≤ K) (hCs : 0 ≤ Cs)
    (htime : flowTime L β - flowTime L β₀ = K * Real.log (1 / j))
    (hsmall : H * j ^ (1 / 288 : ℝ) ≤ 1 / 200) (c2 : 3 * H * j ≤ 1 / 12)
    (c3 : 20 < j ^ (-(1 / 400 : ℝ))) (c4 : H ^ 3 * j ≤ Real.pi ^ 6 * continuumC4)
    (hlam : ∀ b ∈ Icc β₀ β, j / H ≤ flowLambda L b)
    (hlamU : ∀ b ∈ Icc β₀ β, flowLambda L b ≤ H * j)
    (hG : ∀ b ∈ Icc β₀ β, H⁻¹ ≤ flowG L b)
    (hV : ∀ b ∈ Icc β₀ β, H⁻¹ ≤ flowV L b)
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
    (hCf1 : 3 * H ≤ Cf)
    (hCf2 : H + 32 * H * Real.exp (3 * H * K) * (1 + 100 * H ^ 2) ≤ Cf)
    (hCf3 : (((4 * (Real.pi ^ 3 / 6) * Cs + 4 * (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ))) /
        (2 * Real.pi) ^ 6 + 3 * (H + 32 * H * Real.exp (3 * H * K) * (1 + 100 * H ^ 2))) /
          continuumC4) ≤ Cf)
    (hprof : ∀ θ : UnitAddTorus (Fin 6),
      max 1 (torusFreqNorm θ * corrLength L β) ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤
        Cs * max 1 (torusFreqNorm θ * corrLength L β) ^ 4 * Real.sqrt j) :
    (∀ b ∈ Icc β₀ β, chiReal L b ^ 3 / corrLength L b ^ 6 ≤
      Real.exp (Cf * j * |Real.log (chiReal L b / chiReal L β)|) *
        (chiReal L β ^ 3 / corrLength L β ^ 6)) ∧
    (∀ h : ℝ, 0 < h → h ≤ K * Real.log (1 / j) →
      (∫⁻ k in {k | 20 * Real.exp ((1 + Cf * j) * h / 2) ≤ torusFreqNorm k * corrLength L β},
        ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (Cf * (Real.exp (-h / 3 + Cf * j * h) + Real.exp (-(K * Real.log (1 / j))) +
        j ^ (1 / 8 : ℝ)))) ∧
    ((∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)) < ⊤ ∧
    |flowV L β ^ 2 * (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)).toReal /
        chiReal L β / flowLambda L β - 1| ≤ Cf * j ^ (1 / 4000000 : ℝ)) := by
  have hH0 : 0 < H := by linarith
  have hbpos : ∀ b ∈ Icc β₀ β, 0 < (b : ℝ) := fun b hb =>
    NNReal.coe_pos.mpr (Auxiliary447.positive_of_lambda ((div_pos hj0 hH0).trans_le (hlam b hb))).1
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hGR : ∀ x ∈ Icc (b : ℝ) β, 0 < flowG L x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := real_mem_window (x := x)
        ⟨(NNReal.coe_le_coe.mpr hb.1).trans hx.1, hx.2⟩
      exact (inv_pos.mpr hH0).trans_le (hG y hy)
    have huR : ∀ x ∈ Icc (b : ℝ) β, |uRate L x| ≤ H * j := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := real_mem_window (x := x)
        ⟨(NNReal.coe_le_coe.mpr hb.1).trans hx.1, hx.2⟩
      exact hu y hy
    refine (a_ratio_bound hL hb.2 (hbpos b hb) hβ hGR huR).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (div_nonneg (pow_nonneg (chiReal_pos (by simpa using hβ)).le 3)
        (pow_nonneg (corrLength_nonneg L β) 6))
    have : 0 ≤ |Real.log (chiReal L b / chiReal L β)| := abs_nonneg _
    nlinarith [mul_nonneg hj0.le this]
  · intro h hh0 hhK
    have htp := tail_part h_bounded_marks_boundary_pairing h_fourier_attachment_second_evolution
      hL hββ hβ hH hj0 hj1 hK htime hsmall hlam hG hu hbd hphi herr hhigh hin hh0 hhK
    have hsub : {k : UnitAddTorus (Fin 6) | 20 * Real.exp ((1 + Cf * j) * h / 2) ≤
        torusFreqNorm k * corrLength L β} ⊆
        {k | 20 * Real.exp ((1 + 3 * H * j) * h / 2) ≤ torusFreqNorm k * corrLength L β} := by
      intro k hk
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) hk
      have : 3 * H * j * h ≤ Cf * j * h := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf1 hj0.le) hh0.le
        linarith
      nlinarith
    refine (lintegral_mono_set hsub).trans (htp.trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : Real.exp (-h / 3 + 3 * H * j * h) ≤ Real.exp (-h / 3 + Cf * j * h) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf1 hj0.le) hh0.le
      nlinarith
    have hp : 0 ≤ j ^ (1 / 8 : ℝ) := by positivity
    have hs := add_le_add (add_le_add h1 (le_refl (Real.exp (-(K * Real.log (1 / j)))))) (le_refl (j ^ (1 / 8 : ℝ)))
    have hnn : 0 ≤ Real.exp (-h / 3 + 3 * H * j * h) + Real.exp (-(K * Real.log (1 / j))) +
        j ^ (1 / 8 : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right hCf2 hnn).trans (mul_le_mul_of_nonneg_left hs (by linarith [show 0 < H + 32 * H * Real.exp (3 * H * K) * (1 + 100 * H ^ 2) by positivity]))
  · obtain ⟨hlt, hle⟩ := square_part h_bounded_marks_boundary_pairing
      h_fourier_attachment_second_evolution hL hββ hβ hH hj0 hj1 hK hCs htime hsmall c2 c3 c4
      hlam hlamU hG hV hu hbd hphi herr hhigh hin hprof
    exact ⟨hlt, hle.trans (mul_le_mul_of_nonneg_right hCf3 (by positivity))⟩

/-- The smallness conditions on `j` used throughout. -/
theorem small_j {H : ℝ} (hH : 1 ≤ H) :
    ∃ j₁ : ℝ, 0 < j₁ ∧ j₁ < 1 ∧ ∀ j : ℝ, 0 < j → j < j₁ →
      H * j ^ (1 / 288 : ℝ) ≤ 1 / 200 ∧ 3 * H * j ≤ 1 / 12 ∧
      20 < j ^ (-(1 / 400 : ℝ)) ∧ H ^ 3 * j ≤ Real.pi ^ 6 * continuumC4 := by
  have hH0 : 0 < H := by linarith
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  refine ⟨min (1 / 2) (min (1 / (36 * H)) (min (Real.pi ^ 6 * continuumC4 / H ^ 3)
    (min ((1 / (200 * H)) ^ 288) ((1 / 21) ^ 400)))), by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro j hj0 hj
  have h1 : j < 1 / (36 * H) := hj.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : j < Real.pi ^ 6 * continuumC4 / H ^ 3 :=
    hj.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 : j < (1 / (200 * H)) ^ 288 :=
    hj.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have h4 : j < (1 / 21) ^ 400 :=
    hj.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Real.rpow_le_rpow hj0.le h3.le (by norm_num : (0 : ℝ) ≤ 1 / 288)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
    norm_num at this
    rw [show H * j ^ (1 / 288 : ℝ) = (200 * H) * j ^ (1 / 288 : ℝ) / 200 by ring]
    have h5 : (200 * H) * j ^ (1 / 288 : ℝ) ≤ 1 := by
      have h6 : j ^ (1 / 288 : ℝ) ≤ (200 * H)⁻¹ := by
        refine this.trans (le_of_eq ?_)
        field_simp
      calc (200 * H) * j ^ (1 / 288 : ℝ) ≤ (200 * H) * (200 * H)⁻¹ := by gcongr
        _ = 1 := by field_simp
    linarith
  · rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  · have := Real.rpow_lt_rpow hj0.le h4 (by norm_num : (0 : ℝ) < 1 / 400)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
    norm_num at this
    rw [Real.rpow_neg hj0.le]
    have hp : 0 < j ^ (1 / 400 : ℝ) := Real.rpow_pos_of_pos hj0 _
    rw [lt_inv_comm₀ (by norm_num) hp]
    linarith
  · rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith

end Auxiliary2980
end Z6
