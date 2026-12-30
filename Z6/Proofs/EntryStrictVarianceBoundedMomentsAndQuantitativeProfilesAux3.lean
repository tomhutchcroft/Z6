module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
public import Z6.Assembly.PolynomialAttachmentOnInitialHistory
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Sharpness

/-! # Entry strict variance, bounded moments and quantitative profiles: polynomial test bound -/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2227

/-- A time level between `1` and the time of `β` is attained at some `b₀ ∈ [1/2, β]`. -/
theorem entryStrictVar_exists_level_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {s : ℝ} (hs1 : 1 ≤ s) (hs : s ≤ flowTime L β) :
    ∃ b0 : ℝ≥0, 1 / 2 ≤ (b0 : ℝ) ∧ b0 ≤ β ∧ flowTime L b0 = s := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hhalf : (1 / 2 : ℝ) ≤ β := by
    by_contra h
    rw [not_le] at h
    have hfin : susceptibility L (1 / 2 : ℝ≥0) ≠ ⊤ := by
      have h := PercLib.Percolation.Bond.chi_intensity_lt_top (Bridge.boxKernel L) 1
        (Auxiliary269.rowSum_boxKernel_le hL) (1 / 2 : ℝ≥0) (by
          rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
          simp [ENNReal.inv_lt_one]) 0
      rw [Bridge.susceptibility_eq_chi]
      exact h.ne
    have hle : β ≤ (1 / 2 : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact h.le
    have := Auxiliary269.time_mono (L := L) hle hfin
    have h2 := Auxiliary269.flowTime_half_lt hL
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; rfl
    rw [e] at this
    linarith
  have hcont : ContinuousOn (flowTime L) (Set.Icc (1 / 2 : ℝ) β) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ'
    have han := (Auxiliary269.analyticOnNhd_chiReal L x ⟨hx0, hxc⟩).continuousAt
    exact (han.log (chiReal_pos hxc).ne').continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hhalf hcont
    (show s ∈ Set.Icc (flowTime L (1 / 2)) (flowTime L β) from
      ⟨by linarith [Auxiliary269.flowTime_half_lt hL], hs⟩)
  exact ⟨⟨x, by linarith [hx.1]⟩, hx.1, hx.2, he⟩

/-- Eventual smallness conditions for the lookback window. -/
theorem entryStrictVar_eventually_window (K j0 : ℝ) (hK : 1 ≤ K) (hj0 : 0 < j0) :
    ∃ L1 : ℕ, 1 ≤ L1 ∧ ∀ L : ℕ, L1 ≤ L → entryJ L < j0 ∧
      K * Real.log (1 / entryJ L) + entryS0 L / 32 ≤ entryS0 L / 2 ∧ 32 ≤ entryS0 L := by
  have hev : ∀ᶠ L : ℕ in atTop, max (3 * K) 5 ≤ Real.log (rangeCount L) :=
    tendsto_log_rangeCount.eventually_ge_atTop _
  obtain ⟨L2, hL2⟩ := eventually_atTop.1 hev
  refine ⟨max (max L2 1) (⌈1 / j0⌉₊ + 1), le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro L hL
  have hL2' : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLj : ⌈1 / j0⌉₊ + 1 ≤ L := le_trans (le_max_right _ _) hL
  have hx := hL2 L hL2'
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Auxiliary269.entryJ_le hL1
    have hL' : 1 / j0 < (L : ℝ) := by
      have := Nat.le_ceil (1 / j0)
      have h2 : ((⌈1 / j0⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hLj
      push_cast at h2
      linarith
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
    calc entryJ L ≤ 1 / (2 * L) := h1
      _ < j0 := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hj0] at hL'
        nlinarith
  · have e : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
      rw [entryJ, one_div, inv_inv]
    rw [e, entryS0_eq]
    have hx0 := le_trans (le_max_left _ _) hx
    nlinarith [le_max_left (3 * K) 5, le_max_right (3 * K) 5]
  · rw [entryS0_eq]
    have := le_trans (le_max_right _ _) hx
    nlinarith

/-- The polynomial test bound of the cycle profiles on `[s₀/2, s₀]`, from the window facts. -/
theorem entryStrictVar_cform (m : ℕ) (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ)
    (hrest : ∃ L2 : ℕ, ∀ L : ℕ, L2 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let hsB (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
      j / H ≤ flowLambda L β ∧ flowLambda L β ≤ H * j ∧
      H⁻¹ ≤ flowG L β ∧ flowG L β ≤ H ∧ H⁻¹ ≤ flowV L β ∧ flowV L β ≤ H ∧
      |gRate L β| + |vRate L β| + |uRate L β| ≤ H * j ∧
      |timeDeriv L (flowLambda L) β| ≤ H * j ^ 2 ∧
      eta1 L β + eta2 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (H * j) ∧
      boundaryMass L β ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)) ∧
      (∫⁻ k, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal H ∧
      (∀ k, torusFreqNorm k * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
        F22.operatorProfileError L β k ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
        F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
          ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32) ∧
      (∫⁻ k, hsB k ∂nuMeasure L β) ≤ ENNReal.ofReal (H / flowG L β ^ 4))
    (hmom : ∀ N : ℕ, ∃ L1 : ℕ, ∀ L : ℕ, L1 ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        volumeMoment L β n ≤ ENNReal.ofReal (Mv n * chiReal L β * zetaReal L β ^ (n - 1)) ∧
        twoPointMoment L β (2 * n) + sigmaMoment L β (2 * n) ≤
          Ms n * corrLength L β ^ (2 * n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * entryJ L ^ (-(1 / 128 : ℝ)) →
      let X := fourierMark θ
      let inner := clusterInner L β
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
        Integrable (fun q => conj (f q.1) * contactOperator L β g q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (f q.1) * X q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (X q.1) * g q.1) (rootedLaw L β) ∧
        ‖inner f (contactOperator L β g) -
          (F22.scalarAttachmentRatio L β θ : ℂ) * inner f X * inner X g‖ ≤
            C / c * entryJ L ^ (1 / 600 : ℝ) := by
  obtain ⟨N, K, hK, C, hC, j0, hj0, hmain⟩ :=
    polynomial_attachment_on_initial_history m H hH Mv Ms
  obtain ⟨L2, hL2⟩ := hrest
  obtain ⟨L1, hL1⟩ := hmom N
  obtain ⟨L3, hL3one, hL3⟩ := entryStrictVar_eventually_window K j0 hK hj0.1
  refine ⟨C, hC, max (max L1 L2) L3, le_trans hL3one (le_max_right _ _), ?_⟩
  intro L hL β hβ h1 h2 θ c hc hcphi hθ
  have hL1' : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2' : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3' : L3 ≤ L := le_trans (le_max_right _ _) hL
  have hLone : 1 ≤ L := le_trans hL3one hL3'
  obtain ⟨hjsmall, hlook, hs32⟩ := hL3 L hL3'
  have hlogeq : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [entryJ, one_div, inv_inv]
  have hlogj : 0 ≤ Real.log (1 / entryJ L) := by
    rw [hlogeq]
    exact Real.log_nonneg (by exact_mod_cast rangeCount_pos hLone)
  have hjpos : 0 < entryJ L := entryJ_pos hLone
  have hS1 : 1 ≤ flowTime L β - K * Real.log (1 / entryJ L) := by
    have : 0 ≤ K * Real.log (1 / entryJ L) := mul_nonneg (by linarith) hlogj
    linarith
  have hS2 : flowTime L β - K * Real.log (1 / entryJ L) ≤ flowTime L β := by
    have : 0 ≤ K * Real.log (1 / entryJ L) := mul_nonneg (by linarith) hlogj
    linarith
  obtain ⟨b0, hb0half, hb0β, hb0t⟩ := entryStrictVar_exists_level_time hLone hβ hS1 hS2
  have hstart : entryS0 L / 32 ≤ flowTime L b0 := by
    rw [hb0t]; linarith
  have hmain' := hmain (entryJ L) ⟨hjpos, hL3 L hL3' |>.1⟩ L hLone b0 β hb0β hβ
    (by rw [hb0t]; ring)
  have hkey : ∀ b : ℝ≥0, b ∈ Set.Icc b0 β → (b : ℝ≥0∞) < criticalIntensity L ∧
      entryS0 L / 32 ≤ flowTime L b ∧ flowTime L b ≤ entryS0 L := by
    intro b hb
    have hbc : (b : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hb.2) hβ
    have hbc' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hbc
    have hβc' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    refine ⟨hbc, ?_, ?_⟩
    · have := Auxiliary269.flowTime_mono_real (a := (b0 : ℝ)) (b := (b : ℝ)) b0.coe_nonneg
        (by exact_mod_cast hb.1) hbc'
      linarith
    · have := Auxiliary269.flowTime_mono_real (a := (b : ℝ)) (b := (β : ℝ)) b.coe_nonneg
        (by exact_mod_cast hb.2) hβc'
      linarith
  have hres := hmain' ?_ θ c hc hcphi hθ
  · obtain ⟨hsum, hrest'⟩ := hres
    refine ⟨hsum, fun f g hf hg hfg => ?_⟩
    have := hrest' f g hf hg hfg
    simpa [F22.scalarAttachmentRatio] using this
  · intro b hb
    obtain ⟨hbc, hlo, hhi⟩ := hkey b hb
    have hL2b := hL2 L hL2' b hbc hlo hhi
    have hL1b := hL1 L hL1' b hbc hlo hhi
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := hL2b
    exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, hL1b, f10, f11, f12, f13, f14, f15⟩

end Auxiliary2227
end Z6
