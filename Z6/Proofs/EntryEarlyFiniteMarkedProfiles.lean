module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.BoxTruncation
import Z6.Proofs.LambdaFlow
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Bridge.Critical

/-! # Finite marked profiles on the early history -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary597

private abbrev Site := Fin 6 → ℤ

private theorem convSum {f g : Site → ℝ} (hf : Summable f) (hg : Summable g) :
    HasSum (f ⋆ᵣ₊ g) ((∑' a, f a) * ∑' b, g b) := by
  have h := summable_mul_of_summable_norm hf.norm hg.norm
  rw [hf.tsum_mul_tsum hg h]
  refine (h.hasSum.tsum_fiberwise (fun p : Site × Site => p.1 + p.2)).congr_fun fun z => ?_
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : DiscreteConvolution.addFiber z ≃
      ((fun p : Site × Site => p.1 + p.2) ⁻¹' {z} : Set (Site × Site)) :=
    Equiv.subtypeEquivRight (fun _ => DiscreteConvolution.mem_addFiber)
  exact e.tsum_eq (fun p => f p.1.1 * g p.1.2)

private theorem weightAdd (p : ℕ) (a b : Site) :
    ‖latticeEuclid (a + b)‖ ^ p ≤
      2 ^ p * (‖latticeEuclid a‖ ^ p + ‖latticeEuclid b‖ ^ p) := by
  have h : latticeEuclid (a + b) = latticeEuclid a + latticeEuclid b := by
    ext i
    simp [latticeEuclid]
  rw [h]
  calc
    _ ≤ (2 * max ‖latticeEuclid a‖ ‖latticeEuclid b‖) ^ p := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_add_le _ _).trans (by
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _))
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖latticeEuclid a‖ ‖latticeEuclid b‖ with hab | hab
      · rw [max_eq_right hab]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hab]; exact le_add_of_nonneg_right (by positivity)

private theorem convMoment (p : ℕ) {f g : Site → ℝ}
    (hf : HasSum f 1) (hg : HasSum g 1) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (sf : Summable fun x => ‖latticeEuclid x‖ ^ p * f x)
    (sg : Summable fun x => ‖latticeEuclid x‖ ^ p * g x) :
    Summable (fun z => ‖latticeEuclid z‖ ^ p * (f ⋆ᵣ₊ g) z) ∧
    ∑' z, ‖latticeEuclid z‖ ^ p * (f ⋆ᵣ₊ g) z ≤
      2 ^ p * ((∑' x, ‖latticeEuclid x‖ ^ p * f x) + ∑' x, ‖latticeEuclid x‖ ^ p * g x) := by
  let w (x : Site) := ‖latticeEuclid x‖ ^ p
  have h := ((convSum sf hg.summable).add (convSum hf.summable sg)).mul_left (2 ^ p)
  rw [hf.tsum_eq, hg.tsum_eq, mul_one, one_mul] at h
  have hle (z : Site) : w z * (f ⋆ᵣ₊ g) z ≤
      2 ^ p * (((fun x => w x * f x) ⋆ᵣ₊ g) z + (f ⋆ᵣ₊ (fun x => w x * g x)) z) := by
    simp only [DiscreteConvolution.addRingConvolution_apply]
    have fib {u v : Site → ℝ} (hu : Summable u) (hv : Summable v) :
        Summable fun a : DiscreteConvolution.addFiber z => u a.1.1 * v a.1.2 :=
      (summable_mul_of_summable_norm hu.norm hv.norm).subtype _
    rw [← (fib sf hg.summable).tsum_add (fib hf.summable sg), ← tsum_mul_left,
      ← tsum_mul_left]
    refine ((fib hf.summable hg.summable).mul_left _).tsum_le_tsum (fun a => ?_)
      (((fib sf hg.summable).add (fib hf.summable sg)).mul_left _)
    have he : a.1.1 + a.1.2 = z := DiscreteConvolution.mem_addFiber.mp a.2
    have hw := weightAdd p a.1.1 a.1.2
    rw [he] at hw
    exact (mul_le_mul_of_nonneg_right hw (mul_nonneg (nf a.1.1) (ng a.1.2))).trans_eq
      (by ring)
  have hs := Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) p)
    (tsum_nonneg fun a : DiscreteConvolution.addFiber z => mul_nonneg (nf a.1.1) (ng a.1.2))) hle h.summable
  exact ⟨hs, (hs.tsum_le_tsum hle h.summable).trans_eq h.tsum_eq⟩

private theorem spatial {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) {M : ℝ} (hM : 0 < M)
    (hG : 1 / 2 ≤ flowG L b) (hr : 6 * (L : ℝ) ^ 2 ≤ corrLength L b ^ 2)
    (hs : Summable fun x => ‖latticeEuclid x‖ ^ p * normalizedTwoPoint L b x)
    (hm : twoPointMoment L b p ≤ M * corrLength L b ^ p)
    (hp : ∀ z, sigmaLaw L b z ≤ (flowG L b)⁻¹ *
      (interaction L ⋆ᵣ₊ (normalizedTwoPoint L b ⋆ᵣ₊ normalizedTwoPoint L b)) z) :
    twoPointMoment L b p + sigmaMoment L b p ≤
      (M + 2 * (2 ^ p * (1 + 2 ^ p * (M + M)))) * corrLength L b ^ p := by
  let ξ := corrLength L b
  let μ := normalizedTwoPoint L b
  have hξ := corrLength_nonneg L b
  have hμ : HasSum μ 1 := (tsum_normalizedTwoPoint hb) ▸ (summable_normalizedTwoPoint hb).hasSum
  have hJ : HasSum (interaction L) 1 := (Auxiliary269.tsum_interaction_eq_one hL) ▸
    (Bridge.summable_interaction L).hasSum
  have hle (z : Site) : ‖latticeEuclid z‖ ^ p * interaction L z ≤ ξ ^ p * interaction L z := by
    by_cases hz : z ≠ 0 ∧ ∀ i, |z i| ≤ (L : ℤ)
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ p)
        (Bridge.interaction_nonneg _ _)
      apply (sq_le_sq₀ (norm_nonneg _) hξ).mp
      rw [Auxiliary383.latticeEuclid_sq]
      refine le_trans (Finset.sum_le_sum (g := fun _ => (L : ℝ) ^ 2) (fun i _ => ?_)) ?_
      · rw [sq_le_sq, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
        exact_mod_cast hz.2 i
      · simpa using hr
    · simp [interaction_eq_ite, hz]
  have sj := Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (Bridge.interaction_nonneg L z)) hle (hJ.summable.mul_left _)
  have mj := (sj.tsum_le_tsum hle (hJ.summable.mul_left _)).trans_eq
    ((hJ.mul_left _).tsum_eq.trans (mul_one _))
  have nμ := normalizedTwoPoint_nonneg L b
  obtain ⟨s₂, m₂⟩ := convMoment p hμ hμ nμ nμ hs hs
  have h₂ : HasSum (μ ⋆ᵣ₊ μ) 1 := by
    simpa only [hμ.tsum_eq, one_mul] using convSum hμ.summable hμ.summable
  have n₂ (z : Site) : 0 ≤ (μ ⋆ᵣ₊ μ) z := by
    rw [DiscreteConvolution.addRingConvolution_apply]
    exact tsum_nonneg fun a => mul_nonneg (nμ _) (nμ _)
  obtain ⟨s₃, m₃⟩ := convMoment p hJ h₂ (Bridge.interaction_nonneg L) n₂ sj s₂
  have hG' : 0 < flowG L b := by linarith
  have hl (z : Site) : ‖latticeEuclid z‖ ^ p * sigmaLaw L b z ≤ (flowG L b)⁻¹ *
      (‖latticeEuclid z‖ ^ p * (interaction L ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp z) (by positivity)
  have ss := Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (Auxiliary383.sigmaLaw_nonneg' L b hG'.le z)) hl (s₃.mul_left _)
  have ms := ss.tsum_le_tsum hl (s₃.mul_left _)
  rw [tsum_mul_left] at ms
  have mi : (flowG L b)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hG']; linarith
  have m₂' := m₂.trans (mul_le_mul_of_nonneg_left (add_le_add hm hm) (by positivity))
  have m₃' := m₃.trans (mul_le_mul_of_nonneg_left (add_le_add mj m₂') (by positivity))
  refine (add_le_add hm (ms.trans ((mul_le_mul_of_nonneg_left m₃' (by positivity)).trans
    (mul_le_mul_of_nonneg_right mi (by unfold ξ; positivity))))).trans_eq ?_
  unfold ξ
  ring

private theorem rangeSq {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {d : ℝ} (hd : 0 < d) (hQ : d * (L : ℝ) ^ 2 ≤ entryQJ L)
    (ht : 12 / d ≤ flowTime L b) (hS : 1 / 2 ≤ flowS L b / entryQJ L) (hL : 1 ≤ L) :
    6 * (L : ℝ) ^ 2 ≤ corrLength L b ^ 2 := by
  have hχ := chiReal_pos (L := L) (β := b) (by simpa using hb)
  have hχ' : 12 / d ≤ chiReal L b := ht.trans
    ((Real.log_le_sub_one_of_pos hχ).trans (by linarith))
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ' : 0 < entryQJ L := lt_of_lt_of_le (by positivity) hQ
  rw [le_div_iff₀ hQ', flowS, le_div_iff₀ hχ] at hS
  rw [corrLength_sq]
  refine le_trans ?_ hS
  calc
    _ = 1 / 2 * (d * (L : ℝ) ^ 2) * (12 / d) := by field_simp; ring
    _ ≤ _ := by gcongr

private theorem startAt {L : ℕ} {β : ℝ≥0}
    (hd : ∀ b : ℝ≥0, b ≤ β → DifferentiableWithinAt ℝ (flowTime L) (Ici 0) b)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ flowTime L β) :
    ∃ b : ℝ≥0, b ≤ β ∧ flowTime L b = u := by
  have hc : ContinuousOn (flowTime L) (Icc (0 : ℝ) β) := by
    intro x hx
    exact (hd ⟨x, hx.1⟩ hx.2).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc β.coe_nonneg hc
    (show u ∈ Icc (flowTime L 0) (flowTime L β) from
      ⟨by simpa only [flowTime, Auxiliary297.chiReal_zero, Real.log_one] using hu, hu'⟩)
  exact ⟨⟨x, hx.1⟩, hx.2, he⟩

private theorem largeRange {j₀ : ℝ} (hj₀ : 0 < j₀) (B K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℕ in atTop, entryJ L < j₀ ∧ entryJ L * entryR L ^ 2 ≤ 1 ∧
      B * entryR L ≤ entryS0 L / 32 - K * Real.log (1 / entryJ L) := by
  have ht : Tendsto (fun L => (rangeCount L : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans
      (two_mul_le_rangeCount L)) tendsto_id
  have hj : Tendsto entryJ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  filter_upwards [hj.eventually (gt_mem_nhds hj₀), eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop (32 * (B + K)),
    ((Real.tendsto_exp_div_pow_atTop 2).comp tendsto_log_rangeCount).eventually_ge_atTop 4]
    with L hjL hL hl hB he
  have hd : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  change 4 ≤ Real.exp (Real.log (rangeCount L)) / Real.log (rangeCount L) ^ 2 at he
  rw [Real.exp_log hd, le_div_iff₀ (by positivity)] at he
  refine ⟨hjL, ?_, ?_⟩
  · rw [entryR_eq, entryJ, inv_mul_le_iff₀ hd]
    nlinarith
  · have hr : 32 * (B + K) ≤ entryR L := by rw [entryR_eq]; linarith
    have ht : Real.log (1 / entryJ L) ≤ entryR L := by rw [entryR, one_div]; linarith
    rw [entryS0]
    linarith [mul_le_mul_of_nonneg_left ht hK,
      mul_le_mul_of_nonneg_right hr (show 0 ≤ entryR L by linarith [one_le_entryR hL])]

private theorem lambdaBound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : 0 < flowTime L b)
    {j C : ℝ} (hj : 0 < j) (hC : 0 < C) (hlam : flowLambda L b ≤ C * j)
    (hv : |gRate L b| + |vRate L b| + |uRate L b| ≤ C * j) :
    |timeDeriv L (flowLambda L) b| ≤ 3 * C ^ 2 * j ^ 2 := by
  have h0 : 0 < b := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h] at ht
    simp [flowTime, Auxiliary297.chiReal_zero] at ht
  have hp := flowLambda_pos hL (NNReal.coe_pos.mpr h0) (by simpa using hb)
  rw [(lambda_flow_of_inputs box_truncation
    (fun _ h _ h' => subcritical_uniform_integrability h h') hL h0 hb).2,
    abs_mul, abs_of_pos hp]
  have hh : |2 * vRate L b - 3 * uRate L b| ≤ 3 * (C * j) := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (gRate L b), le_abs_self (vRate L b),
      neg_le_abs (vRate L b), le_abs_self (uRate L b), neg_le_abs (uRate L b)]
  exact (mul_le_mul hh hlam hp.le (by positivity)).trans_eq (by ring)

private theorem varianceBound {a b v : ℝ≥0∞} {C H j R : ℝ}
    (hj : 0 < j) (hj1 : j ≤ 1) (hR : j * R ^ 2 ≤ 1) (hC : 0 < C) (hH : 2 * C ≤ H)
    (ha : a + v ≤ ENNReal.ofReal (C * j ^ 2))
    (hb : b ≤ ENNReal.ofReal (C * j ^ 2 * R ^ 2)) :
    a + b + v ≤ ENNReal.ofReal (H * j) := by
  rw [add_right_comm]
  refine (add_le_add ha hb).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * j * j + C * j * (j * R ^ 2) := by ring
    _ ≤ C * j * 1 + C * j * 1 := by gcongr
    _ = 2 * C * j := by ring
    _ ≤ _ := by gcongr

private theorem volumeBound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} {M : ℝ} (hf : volumeMoment L b n < ⊤)
    (hm : (volumeMoment L b n).toReal / (chiReal L b * zetaReal L b ^ (n - 1)) ≤ M) :
    volumeMoment L b n ≤ ENNReal.ofReal (M * chiReal L b * zetaReal L b ^ (n - 1)) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  rw [mul_assoc]
  exact (ENNReal.ofReal_toReal hf.ne).symm.le.trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mp hm))

private theorem freqLe {j r : ℝ} (hj : 0 < j) (hj1 : j ≤ 1)
    (hr : r ≤ 2 * j ^ (-(1 / 1000000 : ℝ))) :
    max 1 r ≤ 4 * j ^ (-(1 / 128 : ℝ)) := by
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1
    (by norm_num : -(1 / 128 : ℝ) ≤ 0)
  have h' := Real.rpow_le_rpow_of_exponent_ge hj hj1
    (by norm_num : -(1 / 128 : ℝ) ≤ -(1 / 1000000 : ℝ))
  exact max_le (by linarith) (by linarith)

end Auxiliary597

open Auxiliary597

set_option linter.unusedVariables false in
/-- The window and output are those of base:early-profiles with the entry parameter j. The
comparison for Δ retains the actual λ. The assumed spatial moments include σ on the full lookback.
-/
theorem entry_early_finite_marked_profiles_of_inputs
    (h_cycle_profiles_on_initial_history : ∀ (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ),
      ∃ N : ℕ, ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ j ∈ Set.Ioo 0 j₀, ∀ L : ℕ, 1 ≤ L → ∀ β₀ β : ℝ≥0,
        β₀ ≤ β → (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β - flowTime L β₀ = K * Real.log (1 / j) →
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
        let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
        let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
          volumeBiased L b (finLift fun C =>
            ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
              ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
        (∀ b ∈ Set.Icc β₀ β,
          j / H ≤ flowLambda L b ∧ flowLambda L b ≤ H * j ∧
          H⁻¹ ≤ flowG L b ∧ flowG L b ≤ H ∧ H⁻¹ ≤ flowV L b ∧ flowV L b ≤ H ∧
          |gRate L b| + |vRate L b| + |uRate L b| ≤ H * j ∧
          |timeDeriv L (flowLambda L) b| ≤ H * j ^ 2 ∧
          eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal (H * j) ∧
          (∀ n : ℕ, 1 ≤ n → n ≤ N →
            volumeMoment L b n ≤ ENNReal.ofReal (Mv n * chiReal L b * zetaReal L b ^ (n - 1)) ∧
            twoPointMoment L b (2 * n) + sigmaMoment L b (2 * n) ≤ Ms n * corrLength L b ^ (2 * n)) ∧
          boundaryMass L b ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)) ∧
          (∫⁻ k, ENNReal.ofReal (phi L b k ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal H ∧
          (∀ k, torusFreqNorm k * corrLength L b ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
            err b k ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
          (∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L b →
            op b k (B b) ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
          (∀ k, op b k (B b) ≤ 33 / 32) ∧
          (∫⁻ k, hsB b k ∂nuMeasure L b) ≤ ENNReal.ofReal (H / flowG L b ^ 4)) →
        let Ω := j ^ (-(1 / 1000000 : ℝ))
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
           |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ C * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
        let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
          (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
        Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
          (rootedLaw L β) ∧
        ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
        square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ))
    (h_entry_coarse_early_regime :
        ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        (∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let J := fun z => ENNReal.ofReal (interaction L z)
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
            let d := fun θ => 1 - (Jhat θ).re
            0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
            DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
            |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
            eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
            eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
            (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
            (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
        (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
        (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
            twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_early_alternating_operator :
        ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧
        (∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d := fun θ => 1 - (Jhat θ).re
          let G := flowG L β
          let B := markedBlock L β (fun _ _ _ _ => 1)
          let raw (θ : UnitAddTorus (Fin 6)) :=
            F22.clusterOperatorNorm L β θ (fun f => B f -
              (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f)
          0 < G ∧ 0 ≤ 1 - G + entryJ L ^ 2 ∧
          boundaryMass L β ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2) ∧
          ∀ θ, raw θ ≤ ENNReal.ofReal (Cabs * Real.sqrt (1 - G + entryJ L ^ 2))) ∧
        ∀ Klook ≥ (0 : ℝ), ∃ C > (Cb : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          C * entryR L ≤ entryS0 L / 32 ∧ EntryOperatorProfiles Cb Cabs Klook C L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            C * entryR L ≤ flowTime L β → flowTime L β < entryS0 L / 32 →
            let j := entryJ L
            let Ω := j ^ (-(1 / 128 : ℝ))
            let ξ := corrLength L β
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
              ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
                markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
                ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
            Cb * entryR L ≤ flowTime L β - Klook * Real.log (1 / j) ∧
            boundaryMass L β ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧
            (∀ θ, let R := max 1 (torusFreqNorm θ * ξ)
              R ≤ 4 * Ω →
              let ψ := F22.psiAtFrequency L β θ
              Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
              ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ ∧
              |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
              |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧
            (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
              F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
            (∀ θ, Ω < torusFreqNorm θ * ξ →
              F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
            (∀ θ, F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
            (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs ∧
            (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs)
    (h_entry_coarse_inputs_for_early_analytic_estimates :
        ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
        ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
        ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
          EntrySigmaFourthMoment Cσ L ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let H := Real.log (1 / entryJ L)
            ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
              |flowTime L β - flowTime L γ| ≤ Klook * H →
              let r := chiReal L γ / chiReal L β
              0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
              c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
              |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
              |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let j := entryJ L
          let H := Real.log (1 / j)
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          Cb * entryR L ≤ flowTime L β - Klook * H ∧
          c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
          |gRate L β| + |vRate L β| + |uRate L β| +
            |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
          lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ order →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
            volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
              ENNReal.ofReal (Cmom k)) ∧
          j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
          (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
          ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
            let r := chiReal L γ / χ
            let scale := (1 - r) / (G * r * χ)
            0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
            |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_pivotal_pointwise_inequalities : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let J := interaction L
        let χ := chiReal L β
        let G := flowG L β
        let atom : (Fin 6 → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
        let convPow (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
          | 0 => atom
          | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
        let τ (b : ℝ) z := (twoPoint L b.toNNReal z).toReal
        let μ := normalizedTwoPoint L β
        0 < G ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        (∀ n : ℕ, Summable (convPow J n) ∧ Summable (convPow (τ β) n)) ∧
        (∀ z, let f := fun b => τ b z
          let fμ := fun b : ℝ => normalizedTwoPoint L b.toNNReal z
          DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ fμ (Set.Ici 0) β ∧
          Summable (fun w => τ β w * τ β (z - w)) ∧
          Summable (fun w => μ w * μ (z - w)) ∧
          Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) ∧
          Summable (fun w => J w * (μ ⋆ᵣ₊ μ) (z - w)) ∧
          derivWithin f (Set.Ici 0) β ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z ∧
          sigmaLaw L β z ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z ∧
          timeDeriv L fμ β ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z - μ z) ∧
        (∀ a r : ℕ, 1 ≤ r → ∀ z,
          let f := fun b => (convPow J a ⋆ᵣ₊ convPow (τ b) r) z
          DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
          Summable (fun w => convPow J (a + 1) w * convPow (τ β) (r + 1) (z - w)) ∧
          derivWithin f (Set.Ici 0) β / (G * χ ^ 2) ≤
            ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z)) :
    ∃ Cb > (0 : ℝ), ∀ Klook ≥ (0 : ℝ), ∃ K ≥ max 1 Klook,
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let Ω := j ^ (-(1 / 1000000 : ℝ))
      let ψ := F22.psiAtFrequency L β
      Cb * entryR L ≤ flowTime L β - K * Real.log (1 / j) ∧
      (∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
        let Φ := volumeBiased L β (fun A =>
          ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
        let u := normalizedMark L β θ
        let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
        let err := F22.operatorProfileError L β θ
        0 < phi L β θ ∧ Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        Φ < ⊤ ∧ err < ⊤ ∧
        (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
          (rootedLaw L β)) ∧
        |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| +
          |F22.scalarAttachmentRatio L β θ - 1| +
          |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
          |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) ∧
        markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
        let F (A : Set (Fin 6 → ℤ)) := (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
        Integrable (fun q => F q.1) (rootedLaw L β) ∧
        ‖volumeBiasedComplex L β (fun _ => F) - (∏ i, ψ (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧
      let square := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
      let Δ := flowV L β ^ 2 * square.toReal / chiReal L β
      square < ⊤ ∧ 0 < flowLambda L β ∧ |Δ / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ) := by
  obtain ⟨Bc, C, c, hBc, hC, hc, Lc, hLc, coarse, close, vol, space⟩ :=
    h_entry_coarse_early_regime
  obtain ⟨Le, hLe, near⟩ := close (1 / 2) (by norm_num)
  obtain ⟨Bo, A, hBo, hA, -, ops⟩ := h_entry_early_alternating_operator
  -- Use the operator estimates at zero lookback so D is fixed before the cycle history.
  obtain ⟨D, hD, Lo, -, op⟩ := ops 0 le_rfl
  obtain ⟨Ba, _, _, hBa, -, -, analytic⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨d, _, hd, -, hq⟩ := entry_parameters.2
  have hD0 := hBo.trans hD
  obtain ⟨H, hH, hi, hC₂, hC₃, hA₁, hD₁⟩ :
      ∃ H : ℝ, 2 ≤ H ∧ c⁻¹ ≤ H ∧ 2 * C ≤ H ∧ 3 * C ^ 2 ≤ H ∧ 16 * A ≤ H ∧ D ≤ H := by
    refine ⟨2 + c⁻¹ + 2 * C + 3 * C ^ 2 + 16 * A + D, ?_⟩
    have := inv_pos.mpr hc
    split_ands <;> linarith only [this, hC, sq_nonneg C, hA, hD0]
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := zero_lt_one.trans_le hH1
  have hCH : C ≤ H := by linarith
  have hAH : A ≤ H := by linarith
  -- Choose moment constants for every order, then take a finite maximum of thresholds.
  choose! Mv _ Lv _ hv using vol
  choose Ms hMs Ls _ hs using space
  let S (n : ℕ) := Ms n + 2 * (2 ^ (2 * n) * (1 + 2 ^ (2 * n) * (Ms n + Ms n)))
  obtain ⟨N, K, hK, E, hE, j₀, hj₀, cycle⟩ := h_cycle_profiles_on_initial_history H hH1 Mv S
  refine ⟨Ba, hBa, ?_⟩
  intro Klook hk
  have hK0 := zero_le_one.trans hK
  obtain ⟨_, _, _, -, -, La, -, ha⟩ :=
    analytic (max K Klook) 1 0 (le_max_of_le_left hK0) zero_lt_one
  obtain ⟨Lr, hr⟩ := eventually_atTop.1 (largeRange hj₀.1 (max Bc (max D (12 / d))) K hK0)
  let T := (Finset.range (N + 1)).sup (fun n => max (Lv n) (Ls n))
  refine ⟨max K Klook, max_le_max hK le_rfl, E, hE,
    max Le (max Lo (max La (max Lr T))), (hLc.trans hLe).trans (le_max_left ..), ?_⟩
  intro L hL β hβ ht ht'
  simp only [max_le_iff] at hL
  obtain ⟨he, ho, haL, hrL, hT⟩ := hL
  have hL := (hLc.trans hLe).trans he
  have hj := entryJ_pos hL
  obtain ⟨hsmall, hR, hstart⟩ := hr L hrL
  have hj1 := (hsmall.trans hj₀.2).le
  have hlog : 0 ≤ Real.log (1 / entryJ L) := Real.log_nonneg ((le_div_iff₀ hj).2 (by simpa))
  have hR0 := zero_lt_one.trans_le (one_le_entryR hL)
  have hmin := hstart.trans (sub_le_sub ht le_rfl)
  have hmin' := (mul_le_mul_of_nonneg_right (le_max_left ..) hR0.le).trans hmin
  have piv (b : ℝ≥0) (hb : b ≤ β) := h_entry_pivotal_pointwise_inequalities L hL b
    ((ENNReal.coe_le_coe.mpr hb).trans_lt hβ)
  -- The cycle theorem needs equality for its own K, even if Klook is larger.
  obtain ⟨b₀, hb₀, heq⟩ := startAt (β := β) (fun b hb => (piv b hb).2.2.1)
    ((mul_pos hBc hR0).le.trans hmin') (sub_le_self _ (mul_nonneg hK0 hlog))
  have hist := cycle (entryJ L) ⟨hj, hsmall⟩ L hL b₀ β hb₀ hβ (by rw [heq]; ring)
  obtain ⟨hθ, hk', hsq, hΔ⟩ := hist (by
    intro b hb
    have hb' := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
    have t₀ := Auxiliary269.time_mono hb.1 (susceptibility_lt_top hb').ne
    rw [heq] at t₀
    have t₁ := (Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans ht'
    have tc := hmin'.trans t₀
    have toper := (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left D (12 / d))) hR0.le).trans (hmin.trans t₀)
    have td : 12 / d ≤ flowTime L b :=
      (le_mul_of_one_le_right (by positivity) (one_le_entryR hL)).trans
        ((mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right D _)) hR0.le).trans
          (hmin.trans t₀))
    obtain ⟨hg, -, -, -, -, -, -, hl, hu, hvu, hη, hη', -⟩ :=
      (coarse L (hLe.trans he)).2.2.2 b hb' tc t₁
    have hn := near L he b hb' tc t₁
    have ng := abs_nonneg (flowG L b - 1)
    have nv := abs_nonneg (flowV L b - 1)
    have ns := abs_nonneg (flowS L b / entryQJ L - 1)
    have hg' : 1 / 2 ≤ flowG L b ∧ flowG L b ≤ 2 := by
      constructor <;> linarith only [hn, nv, ns, abs_le.mp
        (show |flowG L b - 1| ≤ 1 / 2 by linarith only [hn, nv, ns])]
    have hv' : 1 / 2 ≤ flowV L b ∧ flowV L b ≤ 2 := by
      constructor <;> linarith only [hn, ng, ns, abs_le.mp
        (show |flowV L b - 1| ≤ 1 / 2 by linarith only [hn, ng, ns])]
    have hs' : 1 / 2 ≤ flowS L b / entryQJ L := by
      linarith only [hn, ng, nv, neg_le_abs (flowS L b / entryQJ L - 1)]
    -- The history may cross the lower endpoint of EntryOperatorProfiles.
    have opb := if h : entryS0 L / 32 ≤ flowTime L b then (op L ho).2.1 b hb' h t₁
      else (op L ho).2.2 b hb' toper (lt_of_not_ge h)
    obtain ⟨-, hbd, -, hlo, hhi, hall, hhs, hφ⟩ := opb
    have ih : H⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hH
    have ic : H⁻¹ ≤ c := (inv_anti₀ (inv_pos.mpr hc) hi).trans_eq (inv_inv c)
    have hmul := mul_le_mul_of_nonneg_right hCH hj.le
    have hopmul := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hD₁ (Real.rpow_nonneg hj.le (1 / 288 : ℝ)))
    refine ⟨?_, hu.trans hmul, ih.trans hg'.1, hg'.2.trans hH, ih.trans hv'.1, hv'.2.trans hH,
      hvu.trans hmul, (lambdaBound hL hb' (lt_of_lt_of_le (by positivity) td) hj hC hu hvu).trans
        (mul_le_mul_of_nonneg_right hC₃ (sq_nonneg _)),
      varianceBound hj hj1 hR hC hC₂ hη hη', ?_, hbd.trans (ENNReal.ofReal_le_ofReal ?_),
      hφ.trans (ENNReal.ofReal_le_ofReal hAH), fun k hk => (hlo k hk).trans hopmul,
      fun k hk => (hhi k hk).trans hopmul, hall, hhs.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [div_eq_mul_inv, mul_comm]
      exact (mul_le_mul_of_nonneg_right ic hj.le).trans hl
    · intro n hn hn'
      have hle : max (Lv n) (Ls n) ≤ L :=
        (Finset.le_sup (f := fun i => max (Lv i) (Ls i))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))).trans hT
      obtain ⟨hfin, hvol⟩ := hv n hn L (max_le_iff.mp hle).1 b hb' tc t₁
      obtain ⟨hsum, hm⟩ := hs n L (max_le_iff.mp hle).2 b hb' tc t₁
      exact ⟨volumeBound hb' hfin hvol,
        spatial hL hb' (2 * n) (hMs n) hg'.1 (rangeSq hb' hd (hq L hL).1 td hs' hL) hsum hm
          (fun z => ((piv b hb.2).2.2.2.2.1 z).2.2.2.2.2.2.2.1)⟩
    · refine mul_le_mul hAH ?_ (sq_nonneg _) hH0.le
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
    · rw [le_div_iff₀ (pow_pos hg 4)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hg'.2 4) hA.le).trans
        (by linarith only [hA₁]))
  -- The analytic input gives the requested margin and positivity of the actual coupling.
  have han := (ha L haL).2.2.2.2.2 β hβ ht ht'
  refine ⟨han.1, ?_, hk', hsq, han.2.2.2.2.2.2.1, hΔ⟩
  intro θ hθ'
  have hlow := ((op L ho).2.1 β hβ ht ht').2.2.1 θ (freqLe hj hj1 hθ')
  have hpos : 0 < F22.psiAtFrequency L β θ := by
    unfold F22.psiAtFrequency profilePsi
    positivity
  have h := hθ θ hθ'
  simp only [Real.toNNReal_coe] at h
  exact ⟨(div_pos hpos hD0).trans_le hlow.2.1, h.2.1, h.2.2.2.1, h.2.2.1, h.1, h.2.2.2.2⟩

end Z6
