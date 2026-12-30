module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux

/-!
# Filtering the integrated scalar transport equations

The scalar transport errors are small on the real interval. Analytic transfer controls their
filters and the filter of the H error derivative. In the auxiliary module, Cauchy bounds on
individual tests give integrable bounds at every derivative order, first for the clock laws and
then in intensity.
-/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology Pointwise ComplexConjugate

namespace Z6

namespace ClockFilteredIntegratedTransportIdentityV2

open Auxiliary706 Set Filter
noncomputable section

private theorem analytic_estimate {f : ℝ → ℝ} {F : ℂ → ℂ}
    {A B x c : ℝ} (hB : 0 < B) (hx : 0 < x)
    (he : ∀ u : ℝ, F u = (f u : ℂ))
    (h : ∀ u ∈ Icc (0 : ℝ) (1/2), |f u| ≤ B * u * x^c) (m : ℕ) (hm : 1 ≤ m) :
    let D := Metric.closedBall (1/4 : ℂ) (1/8)
    (∀ (E : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ E D →
      (∀ z ∈ D, ‖E z‖ ≤ M) →
      (∀ y ∈ Icc (1/8 : ℝ) (3/8), ‖E (y : ℂ)‖ ≤ ε) →
      ∀ n : ℕ, 1 ≤ n →
      ‖clockFilter n E‖ ≤ 8^n * Real.sqrt (M*ε) ∧
      ‖clockFilter n (deriv E)‖ ≤ 32 * ((n : ℝ)+1) * 8^n * Real.sqrt (M*ε)) →
    AnalyticOnNhd ℂ F D → (∀ z ∈ D, ‖F z‖ ≤ A) →
    |clockFilter m f| ≤ 8^m * Real.sqrt (A * (B * x^c)) ∧
    |clockFilter m (deriv f)| ≤ 32 * ((m : ℝ)+1) * 8^m * Real.sqrt (A * (B * x^c)) := by
  intro D htr ha hd
  have hr (y : ℝ) (hy : y ∈ Icc (1/8 : ℝ) (3/8)) : ‖F y‖ ≤ B * x^c := by
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    apply (h y ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB.le (by linarith [hy.2]))
      (by positivity)
  obtain ⟨a,b⟩ := htr F A _ ha hd hr m hm
  obtain ⟨p,q⟩ := transfer he (ha _ (Metric.mem_closedBall_self (by norm_num))) m
  exact ⟨p.trans a,q.trans b⟩

private theorem fixed_window {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (ht : (βt : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L βs) (m : ℕ) (hm : 1 ≤ m)
    {A B C c : ℝ} (hB : 0 < B)
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun x : ℝ => clockRadialKernel x r) =
      clockFilterKernel m r)
    (hi : Integrable (clockFilterKernel m) clockRadialMeasure)
    (hb : (∫ r, clockFilterKernel m r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ)^3) :
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    (∀ (E : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ E D →
      (∀ z ∈ D, ‖E z‖ ≤ M) →
      (∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) →
      ∀ (m : ℕ), 1 ≤ m →
      ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
      ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε)) →
    let s := flowTime L βs
    let t := flowTime L βt
    let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
    let u (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
    let J (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
    let N (z : ℝ) := F18.weightedTimeIntegral L s t (u z)
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
      IntervalIntegrable (fun b => weight b * u z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
      |J z - K₁ z * J 0| ≤ B * z * flowLambda L βs ^ c ∧
      |N z - K₂ z * N 0| ≤ B * z * flowLambda L βs ^ c) →
    let JC (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ),
      (weight b : ℂ) * (clockHTransform L b.toNNReal z - clockHProfile z)
    let NC (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ),
      (weight b : ℂ) * (clockMCirc L b.toNNReal z - clockMCircProfile z)
    let KC (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, ((1-r : ℝ) : ℂ) * clockRadialKernel z r
    let LC (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
    let EH (z : ℂ) := JC z - KC z * JC 0
    let EM (z : ℂ) := NC z - LC z * NC 0
    AnalyticOnNhd ℂ EH D → AnalyticOnNhd ℂ EM D →
    (∀ z ∈ D, ‖EH z‖ ≤ A ∧ ‖EM z‖ ≤ A) →
    let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
    let boundary (z : ℝ) := K₁ z + deriv K₁ z
    let JM₀ := F18.weightedTimeIntegral L s t (fun b => clockMCirc L b (0 : ℝ) - clockMCircProfile 0)
    let JH := clockIntegralH L s t
    let stationary (z : ℝ) := clockHProfile z + clockMCircProfile z + deriv clockHProfile z
    let HMd (b : ℝ≥0) (z : ℝ) :=
      clockMTransform L b z + deriv (clockHTransform L b) z
    let test (b : ℝ≥0) := clockFilter m (HMd b)
    let main := clockFilter m boundary * JH + clockFilterKappa m * JM₀ + ℓ * clockFilter m stationary
    (∀ b ∈ Set.Icc βs βt, ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞)
      (clockHTransform L b : ℝ → ℝ) (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) (HMd b) (1 / 4)) ∧
    ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞) K₁ (1 / 4) ∧
    ContDiffAt ℝ (m : ℕ) boundary (1 / 4) ∧
    ContDiffAt ℝ (m : ℕ) stationary (1 / 4) ∧
    IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
    IntervalIntegrable (fun b => weight b * test b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
    IntervalIntegrable (fun b => weight b * clockDiscrepancyH L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
    IntervalIntegrable (fun b => weight b * (clockMCirc L b.toNNReal (0 : ℝ) - clockMCircProfile 0))
      volume (βs : ℝ) (βt : ℝ) ∧
    |F18.weightedTimeIntegral L s t test - main| ≤
      66 * Real.sqrt (A * B) * (m : ℝ) * 8^m * flowLambda L βs ^ (c / 2) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (clockHProfile : ℝ → ℝ) z ∧
      Integrable (fun r => (1 + 2 * r) * clockRadialKernel z r) clockRadialMeasure ∧
      stationary z = ∫ r, (1 + 2 * r) * clockRadialKernel z r ∂clockRadialMeasure) ∧
    |clockFilter m stationary| ≤ 3 * C * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
  intro D htr s t weight K₁ K₂ h u J N hsc JC NC KC LC EH EM ha hd hbnd
      ℓ boundary JM₀ JH stationary HMd test main
  obtain ⟨-, hx, hw⟩ := weight_int hL hst ht hs
  have hℓ : ℓ = ∫ b in (βs : ℝ)..(βt : ℝ), weight b := by
    simp only [ℓ, s, t, wti hL hst ht, mul_one, weight]
  have hj (x : ℝ) : JC x = (J x : ℂ) := by
    unfold J
    rw [wti hL hst ht, ← intervalIntegral.integral_ofReal]
    simp only [JC, cast_H, cast_Hp, h, Complex.ofReal_mul, Complex.ofReal_sub, weight]
  have hn (x : ℝ) : NC x = (N x : ℂ) := by
    unfold N
    rw [wti hL hst ht, ← intervalIntegral.integral_ofReal]
    simp only [NC, cast_M, cast_Mp, u, Complex.ofReal_mul, Complex.ofReal_sub, weight]
  let e (x : ℝ) := J x - K₁ x * J 0
  let f (x : ℝ) := N x - K₂ x * N 0
  have he (x : ℝ) : EH x = (e x : ℂ) := by
    have hk : KC x = (K₁ x : ℂ) := cast_K (fun r => 1-r) x
    have hz : JC 0 = (J 0 : ℂ) := by simpa using hj 0
    simp only [EH, hj, hk, hz, e, Complex.ofReal_sub, Complex.ofReal_mul]
  have hf' (x : ℝ) : EM x = (f x : ℂ) := by
    have hk : LC x = (K₂ x : ℂ) := cast_K (fun r => r) x
    have hz : NC 0 = (N 0 : ℂ) := by simpa using hn 0
    simp only [EM, hn, hk, hz, f, Complex.ofReal_sub, Complex.ofReal_mul]
  obtain ⟨h1,h3⟩ := analytic_estimate (c := c) hB hx he
    (fun z hz => (hsc z hz).2.2.1) m hm htr ha (fun z hz => (hbnd z hz).1)
  obtain ⟨h2,-⟩ := analytic_estimate (c := c) hB hx hf'
    (fun z hz => (hsc z hz).2.2.2) m hm htr hd (fun z hz => (hbnd z hz).2)
  obtain ⟨hcd,hg,htest,hfilter,hint⟩ := transport hL hst ht hs m
    (fun z hz => ⟨(hsc z hz).1, (hsc z hz).2.1⟩)
  obtain ⟨hH,hM,hS,hid,hbound⟩ := profiles m hf hi hb
  obtain ⟨hk,hl,hκ⟩ := Auxiliary706.boundary m hf
  obtain ⟨hbdy,hass⟩ := assemble ℓ (J 0) (N 0) (hg (m+1)).1 (hg m).2 hH hM hk hl
  have h0 := hsc 0 (by constructor <;> norm_num)
  have eq0 : h 0 = clockDiscrepancyH L := by
    funext b
    simp only [h, clockHProfile_zero, clockDiscrepancyH]
  have hj0 : J 0 = JH := by unfold J; rw [eq0]; rfl
  refine ⟨hcd, hk, hbdy, hS, hw, htest, ?_, h0.2.1, ?_, hid, hbound⟩
  · rw [← eq0]
    exact h0.1
  let G (x : ℝ) := ∫ b in (βs : ℝ)..(βt : ℝ), weight b * clockHTransform L b.toNNReal x
  let V (x : ℝ) := ∫ b in (βs : ℝ)..(βt : ℝ), weight b * clockMTransform L b.toNNReal x
  -- Only a neighbourhood of the filter point is needed to split the real integrals.
  have near : Icc (0 : ℝ) (1/2) ∈ 𝓝 (1/4 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have heq : e =ᶠ[𝓝 (1/4 : ℝ)] fun z => G z - ℓ * clockHProfile z - J 0 * K₁ z := by
    filter_upwards [near] with z hz
    change F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (h z) - K₁ z * J 0 = _
    rw [wti hL hst ht, hℓ, mul_comm (K₁ z)]
    exact congrArg (· - J 0 * K₁ z) (int_sub hw (hint z hz).1 (clockHProfile z))
  have feq : f =ᶠ[𝓝 (1/4 : ℝ)] fun z => V z - G z - ℓ * clockMCircProfile z - N 0 * K₂ z := by
    filter_upwards [near] with z hz
    change F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (u z) - K₂ z * N 0 = _
    rw [wti hL hst ht, hℓ, mul_comm (K₂ z)]
    exact congrArg (· - N 0 * K₂ z)
      (int_sub₂ hw (hint z hz).2 (hint z hz).1 (clockMCircProfile z))
  have herr := bound_error hm hx h1 h2 h3
  rw [filter_congr heq m, filter_congr feq m, filter_congr heq.deriv m] at herr
  rw [← hass, hκ, hj0] at herr
  unfold s t
  rw [wti hL hst ht]
  exact (show (∫ b in (βs : ℝ)..(βt : ℝ), weight b * test b.toNNReal) =
      clockFilter m V + clockFilter m (deriv G) from hfilter).symm ▸ herr

end
end ClockFilteredIntegratedTransportIdentityV2

open ClockFilteredIntegratedTransportIdentityV2
open Auxiliary706

/-- Conditional on scalar transport, analytic transfer, the radial product identities and the radial
inverse power bound. -/
theorem clock_filtered_integrated_transport_identity_of_inputs_v2
    (h_clock_integrated_scalar_transport : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (_hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
        let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ K₁ z ∧
          |JH z - K₁ z * JH 0| ≤ C * z * flowLambda L βs ^ c ∧
          |JM z - K₂ z * JM 0| ≤ C * z * flowLambda L βs ^ c ∧
          |deriv JH z - deriv K₁ z * JH 0| ≤ C * flowLambda L βs ^ c)
    (h_clock_analytic_error_transfer :
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    (∀ (E : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ E D →
      (∀ z ∈ D, ‖E z‖ ≤ M) →
      (∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) →
      ∀ (m : ℕ), 1 ≤ m →
      ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
      ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε)) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ q : ℕ, IsClockCutOrder q → ∀ Ce : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop : ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (Klook Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) (ℓ₀ : ℝ), 0 ≤ ℓ₀ →
      ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        1 ≤ clockScale L β →
      ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
        ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
          (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
          (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
          let n := clockScale L β
          let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
            pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
          let asComplex := fun (law : LabelledTest g a → ℝ) (insert : LabelledTest g a → LabelledTest g a)
            (F : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) →
              ((i : Fin g.n) → Fin (a i) → Site) → ℂ) =>
              let part (p : ℂ → ℝ) := law (insert (fun η _ ℓ v => ENNReal.ofReal (p (F η ℓ v))))
              ((part Complex.re - part (fun u => -u.re) : ℝ) : ℂ) +
                Complex.I * ((part Complex.im - part (fun u => -u.im) : ℝ) : ℂ)
          let genuine := exposureG L β g root a
          let alternating := exposureIe L β g root a
          let density (w : EuclideanSpace ℝ (Fin 6)) :=
            profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
          let bounded (E : ℂ → ℂ) :=
            AnalyticOnNhd ℂ E D ∧ ∀ z ∈ D, ‖E z‖ ≤ C
          let claim (insert : LabelledTest g a → LabelledTest g a)
              (m : Measure (EuclideanSpace ℝ (Fin 6)))
              (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
            ∀ (vary : Fin d → Bool) (fixed : Fin d → ℝ),
              (∀ i, fixed i ∈ Set.Icc 0 (1 / 2)) →
              let atZ (z : ℂ) (i : Fin d) : ℂ := if vary i then z else (fixed i : ℂ)
              let F (z : ℂ) (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
                ∏ i, clockTest n (atZ z i) (N η ℓ i)
              let model (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
                (density' w : ℂ) * ∏ i, clockRadialKernel (atZ z i) (profilePsi w)
              (∀ z ∈ D, Integrable (model z) m) ∧
              bounded (fun z => asComplex genuine insert (fun η ℓ _ => F z η ℓ) -
                (∫ w, model z w ∂m)) ∧
              ∀ b : (Fin g.m → Site × Site) →
                  ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0,
                (∀ ℓ v, b ℓ v ≤ 1) →
                let Fb (z : ℂ) := fun η ℓ v => (b ℓ v : ℂ) * F z η ℓ
                bounded (fun z => asComplex genuine insert (Fb z) -
                  asComplex alternating insert (Fb z))
          let one : LabelledTest g a := fun _ _ _ _ => 1
          let massG := exposureSum L β g root
            (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a one
          let massA := exposureSum L β g root
            (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
              ∀ i, g.odd i = true →
                (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
            (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) a one
          massG < ⊤ ∧ massA < ⊤ ∧
          claim id omegaMeasure density ∧
          (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
            ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
              (∀ A v, cap A v ≤ 1) →
              (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
              (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
            let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
              (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
            let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
              let θ : UnitAddTorus (Fin 6) :=
                fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
              let u := normalizedMark L β θ
              let f := finLift fun A : Finset Site =>
                (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                  zetaReal L β ^ (a l)
              (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
            let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * diagonal w *
                ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
            claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity)) ∧
      (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let h (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockHTransform L b.toNNReal z - clockHProfile z)
        let m (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockMCirc L b.toNNReal z - clockMCircProfile z)
        let JH (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), h z b
        let JM (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), m z b
        let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) * clockRadialKernel z r
        let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
        let EH (z : ℂ) := JH z - K₁ z * JH 0
        let EM (z : ℂ) := JM z - K₂ z * JM 0
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) →
        (∫ b in (βs : ℝ)..(βt : ℝ), weight b) ≤ ℓ₀ →
        (∀ z ∈ insert (0 : ℂ) D, IntervalIntegrable (h z) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (m z) volume (βs : ℝ) (βt : ℝ)) ∧
        AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
        ∀ z ∈ D, ‖EH z‖ ≤ C * ℓ₀ ∧ ‖EM z‖ ≤ C * ℓ₀)))
    (h_clock_filter_radial_product_identities : ∀ (m : ℕ) (_hm : 1 ≤ m),
    ∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
      let g (z : ℝ) := clockRadialKernel z r ^ k
      ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
      clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
      clockFilter m g =
        ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
          ((1 + r / 4) ^ (k - 1))⁻¹)
    (h_clock_filtered_radial_inverse_power_bound : ∀ (j : ℕ),
    ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary ℓ₀ : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
        ℓ ≤ ℓ₀ →
        ∀ m ≥ 3 * q + 10,
          let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
          let boundary (z : ℝ) := K₁ z + deriv K₁ z
          let JM₀ := F18.weightedTimeIntegral L s t (fun b => clockMCirc L b (0 : ℝ) - clockMCircProfile 0)
          let JH := clockIntegralH L s t
          let stationary (z : ℝ) := clockHProfile z + clockMCircProfile z + deriv clockHProfile z
          let HMd (b : ℝ≥0) (z : ℝ) :=
            clockMTransform L b z + deriv (clockHTransform L b) z
          let test (b : ℝ≥0) := clockFilter m (HMd b)
          let main := clockFilter m boundary * JH + clockFilterKappa m * JM₀ + ℓ * clockFilter m stationary
          (∀ b ∈ Set.Icc βs βt, ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞)
            (clockHTransform L b : ℝ → ℝ) (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) (HMd b) (1 / 4)) ∧
          ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞) K₁ (1 / 4) ∧
          ContDiffAt ℝ (m : ℕ) boundary (1 / 4) ∧
          ContDiffAt ℝ (m : ℕ) stationary (1 / 4) ∧
          IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * test b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * clockDiscrepancyH L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * (clockMCirc L b.toNNReal (0 : ℝ) - clockMCircProfile 0))
            volume (βs : ℝ) (βt : ℝ) ∧
          |F18.weightedTimeIntegral L s t test - main| ≤ clockAdmissibleError E m (flowLambda L βs) ∧
          (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
            DifferentiableAt ℝ (clockHProfile : ℝ → ℝ) z ∧
            Integrable (fun r => (1 + 2 * r) * clockRadialKernel z r) clockRadialMeasure ∧
            stationary z = ∫ r, (1 + 2 * r) * clockRadialKernel z r ∂clockRadialMeasure) ∧
          |clockFilter m stationary| ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
  obtain ⟨τ₀,hτ₀,hh⟩ := h_clock_integrated_scalar_transport Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Ce Cboundary rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₁,hτ₁,hcx⟩ := h_clock_analytic_error_transfer.2 δ M_B c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth q hq Ce
  refine ⟨min τ₀ τ₁,lt_min hτ₀ hτ₁,?_⟩
  intro τ hτ hτ' earlyCut earlyErr Cfixed
  obtain ⟨c,hc,hsc⟩ := hh τ hτ (hτ'.trans (min_le_left _ _)) earlyCut earlyErr Cfixed
  have hc' : 0 < c / 2 := by positivity
  -- The single power triple is fixed here. Only its coefficient uses the late data.
  let a : Set.Ioi (0 : ℝ) := ⟨c / 2,hc'⟩
  let d : Set.Ici (1 : ℝ) := ⟨8, by norm_num⟩
  refine ⟨c / 2,hc',[(1,d,a)],?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hpo
  obtain ⟨B,hB,L₁,hreal⟩ := hsc Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hpo
  obtain ⟨A, -, L₂, hcomplex⟩ := hcx τ hτ (hτ'.trans (min_le_right _ _))
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst Klook Cprofile Cmark Cform (max 0 ℓ₀) (le_max_left _ _)
    profileOrder hpo
  obtain ⟨C,hC,hloc⟩ := h_clock_filtered_radial_inverse_power_bound 0
  let e : ClockErrorTerm := ⟨66 * Real.sqrt (A * max 0 ℓ₀ * B), 1, d, a⟩
  refine ⟨3*C, by positivity, [e], rfl, ?_, ?_, max 1 (max L₁ L₂), ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    dsimp [e]
    positivity
  · simp [e, a]
  intro L hL T hE hstop hv hp hr βs βt hst ht hs ht' s t weight ℓ hℓ m hm
  obtain ⟨hL1,hLs⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hLs
  have hR := hreal L hL₁ T hE hstop hv hp hr βs βt hst ht hs ht'
  have hw := (weight_int hL1 hst ht hs).2.2
  have hℓ' : (∫ b in (βs : ℝ)..(βt : ℝ), weight b) ≤ max 0 ℓ₀ := by
    have he : ℓ = ∫ b in (βs : ℝ)..(βt : ℝ), weight b := by
      simp only [ℓ, s, t, wti hL1 hst ht, mul_one, weight]
    exact he.symm.le.trans (hℓ.trans (le_max_right _ _))
  obtain ⟨-,ha,hd,hbound⟩ := (hcomplex L hL₂ T hE hstop hv hp).2 βs βt hst ht hs ht' hw hℓ'
  have hm1 : 1 ≤ m := by omega
  have hf (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
      clockFilter m (fun x : ℝ => clockRadialKernel x r) = clockFilterKernel m r := by
    simpa only [pow_zero, inv_one, one_mul] using
      (h_clock_filter_radial_product_identities m hm1 0 (Nat.zero_le m) 1 le_rfl r hr).2.2.1
  have hu := hloc m (by omega)
  simp only [pow_zero, inv_one, one_mul] at hu
  have herr : clockAdmissibleError [e] m (flowLambda L βs) =
      66 * Real.sqrt (A * max 0 ℓ₀ * B) * (m : ℝ) * 8^m * flowLambda L βs ^ (c/2) := by
    simp [clockAdmissibleError, e, d, a]
  rw [herr]
  exact fixed_window (A := A * max 0 ℓ₀) (c := c) hL1 hst ht hs m hm1 hB hf hu.1 hu.2
    h_clock_analytic_error_transfer.1 (fun z hz =>
      ⟨(hR z hz).1, (hR z hz).2.1, (hR z hz).2.2.2.2.1, (hR z hz).2.2.2.2.2.1⟩)
    ha hd hbound

end Z6
