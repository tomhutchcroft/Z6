module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CommonBoundaryWeightForm

/-! The analytic pieces of the last step of the general exploration estimate: the success-probability
bound `(p D_L)⁻¹ ≤ 8 G y`, the constant of the exponential term, the truncation remainder, Hölder
on an event, the `L^1`/`L^(2m)` interpolation and the `L^m` assembly (here with almost-everywhere
hypotheses), the truncated rate and the omitted part, and the a.e.-measurability of every function
against the rooted law (a countable sum of point masses). -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2561

/-- `x / 2 ≤ 1 - exp(-x)` for `0 ≤ x ≤ 1`. -/
theorem half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hpos : 0 < x + 1 := by linarith
  have h2 : Real.exp (-x) ≤ (x + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : (x + 1)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

/-- The real-variable core of the bound on `(p D_L)⁻¹`: from the window lower bound on `β - β_y`, `β
≤ 2` and `J ≤ 1/2`, `((1 - exp(-(β - β_y) J)) / J)⁻¹ ≤ 8 G y`. -/
theorem pD_inv_le {β βy J G χ y : ℝ} (hβy0 : 0 ≤ βy) (hβyβ : βy ≤ β) (hβ2 : β ≤ 2)
    (hJ0 : 0 < J) (hJ : J ≤ 1 / 2) (hG : 0 < G) (hχ : 0 < χ) (hy : 0 < y)
    (hyχ : y ≤ χ / 2) (hwin : (1 - y / χ) / (2 * G * (y / χ) * χ) ≤ β - βy) :
    ((1 - Real.exp (-((β - βy) * J))) / J)⁻¹ ≤ 8 * G * y := by
  have hr : 2 * G * (y / χ) * χ = 2 * G * y := by
    rw [mul_assoc (2 * G), div_mul_cancel₀ y hχ.ne']
  rw [hr] at hwin
  have hr2 : y / χ ≤ 1 / 2 := by
    rw [div_le_iff₀ hχ]
    linarith
  have hGy : 0 < G * y := mul_pos hG hy
  have hd : 1 / (4 * (G * y)) ≤ β - βy := by
    refine le_trans ?_ hwin
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd0 : 0 < β - βy := lt_of_lt_of_le (by positivity) hd
  have hx0 : 0 ≤ (β - βy) * J := by positivity
  have hx1 : (β - βy) * J ≤ 1 := by nlinarith
  have hp := half_le_one_sub_exp_neg hx0 hx1
  have hpJ : (β - βy) / 2 ≤ (1 - Real.exp (-((β - βy) * J))) / J := by
    rw [le_div_iff₀ hJ0]
    linarith [show (β - βy) / 2 * J = (β - βy) * J / 2 by ring]
  calc ((1 - Real.exp (-((β - βy) * J))) / J)⁻¹ ≤ ((β - βy) / 2)⁻¹ :=
        inv_anti₀ (by positivity) hpJ
    _ ≤ 8 * G * y := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        have h8 : (8 * G * y)⁻¹ = 1 / (4 * (G * y)) / 2 := by
          field_simp
          ring
        rw [h8]
        linarith

/-- From the inputs `ana:beta-window` and `base:window`: on the history, for `λ^W χ ≤ y ≤ χ/2`, the
reciprocal of `p D_L` with `p = 1 - exp(-(β - β_y) entryJ L)` and `D_L = (entryJ L)⁻¹` is at most `8
G y`. -/
theorem pD_inv_le_of_inputs
    (h_beta_difference_on_common_boundary_window : ∀ (A : ℝ) (_hA : 0 < A)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let x := chiReal L β
          let d := flowLambda L β
          ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
          ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
            (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
              (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x))
    (h_base_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ,
        L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (W : ℝ) (hW : 0 < W) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
        flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
        ((1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L))) / entryJ L)⁻¹ ≤
          8 * flowG L β * chiReal L βy := by
  obtain ⟨L₁, h1⟩ := h_beta_difference_on_common_boundary_window W hW δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨c, hc, -, -, -, -, -, -, L₂, h2⟩ :=
    h_base_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨L₃, h3⟩ := Auxiliary269.exists_entryJ_small (c₀ := 1) (η := 1 / 2) one_pos (by norm_num)
  refine ⟨max (max L₁ L₂) (max L₃ 1), ?_⟩
  intro L hL T hT β hβ hs0 hTβ βy hβy hs0y hlow hhalf
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1' : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hs0nn : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hβhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨hβlo, hβhi, hcG⟩ := h2 L hL2 T hT β hβ hβhalf hTβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβy' : (βy : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hβy) hβ
  have hβy'' : ENNReal.ofReal (βy : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hy : 0 < chiReal L βy := chiReal_pos hβy''
  have hlam : 0 < flowLambda L β :=
    flowLambda_pos hL1' (lt_of_lt_of_le (by norm_num) hβlo) hβ'
  have hG : 0 < flowG L β := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hlam _)) hcG
  have hJ0 : 0 < entryJ L := by
    have h := two_mul_le_rangeCount L
    have hpos : (0 : ℝ) < (rangeCount L : ℕ) := by
      have : 0 < rangeCount L := by omega
      exact_mod_cast this
    unfold entryJ
    positivity
  have hJ : entryJ L ≤ 1 / 2 := by
    have := h3 L hL3 hL1'
    simpa using this
  have hdA : flowLambda L β ^ W ≤ chiReal L βy / chiReal L β := by
    rw [le_div_iff₀ hχ]
    exact hlow
  have hr0 : 0 < chiReal L βy / chiReal L β := div_pos hy hχ
  have hr1 : chiReal L βy / chiReal L β < 1 := by
    rw [div_lt_one hχ]
    linarith
  have heq : chiReal L βy = chiReal L βy / chiReal L β * chiReal L β :=
    (div_mul_cancel₀ _ hχ.ne').symm
  have hwin := (h1 L hL1 T hT β hβ hβhalf hTβ (chiReal L βy / chiReal L β) hdA hr0 hr1 βy hβy'
    hs0y heq).1
  exact pD_inv_le βy.2 (by exact_mod_cast hβy) hβhi hJ0 hJ hG hχ hy hhalf hwin

/-!
### Step 5 of the proof in the paper: the analytic assembly

The pieces below are the measure-free and measure-level parts of the last step: the `n`-dependent
constant `C_ρ` (an exponential beats every power), the truncation remainder `H - min H a ≤ H^(n+1)
/ a^n`, Hölder on an event, the `L^1`/`L^(2m)` interpolation of the omitted part, and the assembly
of `‖U‖_m` from a pointwise exploration bound off an event.
-/

/-- `exp(-(s t)) ≤ (k / (e s))^k t^(-k)` for `k, s, t > 0`. With `k = (n-1)/(2m)` this is the
`n`-dependent constant `C_ρ` of the Hölder term. -/
theorem exp_neg_le_rpow {k s t : ℝ} (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    Real.exp (-(s * t)) ≤ (k / (Real.exp 1 * s)) ^ k * t ^ (-k) := by
  have hst : 0 < s * t := mul_pos hs ht
  have h1 : s * t / k ≤ Real.exp (s * t / k - 1) := by
    have := Real.add_one_le_exp (s * t / k - 1)
    linarith
  have h2 : Real.exp 1 * (s * t) / k ≤ Real.exp (s * t / k) := by
    have he : Real.exp (s * t / k) = Real.exp (s * t / k - 1) * Real.exp 1 := by
      rw [← Real.exp_add]
      ring_nf
    rw [he]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
    calc Real.exp 1 * (s * t) / k = s * t / k * Real.exp 1 := by ring
      _ ≤ _ := this
  have hpos : 0 < Real.exp 1 * (s * t) / k := by positivity
  have h3 : (Real.exp 1 * (s * t) / k) ^ k ≤ Real.exp (s * t) := by
    calc (Real.exp 1 * (s * t) / k) ^ k ≤ Real.exp (s * t / k) ^ k :=
          Real.rpow_le_rpow hpos.le h2 hk.le
      _ = Real.exp (s * t) := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
  have h4 : (k / (Real.exp 1 * s)) ^ k * t ^ (-k) = ((Real.exp 1 * (s * t) / k) ^ k)⁻¹ := by
    rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le,
      ← Real.mul_rpow (by positivity) (by positivity), ← Real.inv_rpow hpos.le]
    congr 1
    field_simp
  rw [h4, Real.exp_neg]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) h3

/-- The truncation remainder: `x - min x a ≤ x^(n+1) / a^n` for `0 < a < ⊤`. -/
theorem sub_min_le_pow_div {x a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (n : ℕ) :
    x - min x a ≤ x ^ (n + 1) / a ^ n := by
  rcases le_total x a with h | h
  · rw [min_eq_left h, tsub_self]
    exact bot_le
  · rw [min_eq_right h]
    refine le_trans tsub_le_self ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ ha0)) (Or.inl (ENNReal.pow_ne_top hat)),
      pow_succ, mul_comm]
    gcongr

/-- Hölder on an event: `‖1_S f‖_p ≤ ‖f‖_q μ(S)^(1/p - 1/q)` for `p ≤ q`. -/
theorem eLpNorm_indicator_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {S : Set α} (hS : NullMeasurableSet S μ)
    {p q : ℝ≥0∞} (hpq : p ≤ q) :
    eLpNorm (S.indicator f) p μ ≤ eLpNorm f q μ * μ S ^ (1 / p.toReal - 1 / q.toReal) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
  calc eLpNorm f p (μ.restrict S)
      ≤ eLpNorm f q (μ.restrict S) * (μ.restrict S) Set.univ ^ (1 / p.toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.restrict.aestronglyMeasurable
    _ ≤ _ := by
        rw [Measure.restrict_apply_univ]
        exact mul_le_mul_left (eLpNorm_restrict_le f q μ S) _

/-- `‖c f‖_m = c ‖f‖_m` for a finite constant `c ∈ ℝ≥0∞`. -/
theorem eLpNorm_const_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {c : ℝ≥0∞} (hc : c ≠ ⊤) {m : ℝ} (hm : 0 < m) :
    eLpNorm (fun x => c * f x) (ENNReal.ofReal m) μ = c * eLpNorm f (ENNReal.ofReal m) μ := by
  have hp0 : ENNReal.ofReal m ≠ 0 := by simpa using hm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (hf.const_mul c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hm.le]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hm.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hm.ne', ENNReal.rpow_one]

/-- The bounded part of the `L^1`/`L^(2m)` interpolation:
`‖min R s‖_m ≤ s^(1 - 1/m) (∫ R)^(1/m)`. -/
theorem eLpNorm_min_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {R : α → ℝ≥0∞} (hR : AEMeasurable R μ) {s : ℝ≥0∞} (hs : s ≠ ⊤) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm (fun x => min (R x) s) (ENNReal.ofReal m) μ ≤
      s ^ (1 - 1 / m) * (∫⁻ x, R x ∂μ) ^ (1 / m) := by
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hp0 : ENNReal.ofReal m ≠ 0 := by simpa using hm0
  have hmeas : AEMeasurable (fun x => min (R x) s) μ := hR.min aemeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hm0.le]
  have hpt : ∀ x, min (R x) s ^ m ≤ s ^ (m - 1) * R x := by
    intro x
    have hsplit : min (R x) s ^ m = min (R x) s ^ (m - 1) * min (R x) s := by
      conv_lhs => rw [show m = (m - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    rw [hsplit]
    gcongr
    · exact min_le_right _ _
    · exact min_le_left _ _
  calc (∫⁻ x, min (R x) s ^ m ∂μ) ^ (1 / m)
      ≤ (∫⁻ x, s ^ (m - 1) * R x ∂μ) ^ (1 / m) := by
        gcongr with x
        exact hpt x
    _ = s ^ (1 - 1 / m) * (∫⁻ x, R x ∂μ) ^ (1 / m) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hs),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        congr 2
        field_simp

/-- The `L^m` assembly of step 5. Split `U = U^a + (U - U^a)` with `U^a ≤ U`; off an event `S` the
truncated rate obeys the exploration bound `U^a ≤ H + B`; on `S` use Hölder against `‖U‖_(2m)`;
the omitted part `U - U^a` is bounded by its mean (truncated at level `s`) and by Hölder against
`‖U‖_(2m)` on the event `U - U^a > s`. -/
theorem eLpNorm_le_of_split {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {m : ℝ} (hm : 1 ≤ m) {U Ua H : α → ℝ≥0∞} (hU : AEMeasurable U μ)
    (hUa : AEMeasurable Ua μ) {S : Set α} (hS : MeasurableSet S) {B s : ℝ≥0∞} (hs : s ≠ ⊤)
    (hUaU : ∀ᵐ x ∂μ, Ua x ≤ U x) (hgood : ∀ᵐ x ∂μ, x ∉ S → Ua x ≤ H x + B) :
    eLpNorm U (ENNReal.ofReal m) μ ≤
      (eLpNorm H (ENNReal.ofReal m) μ + B +
          eLpNorm U (ENNReal.ofReal (2 * m)) μ * μ S ^ (1 / (2 * m))) +
        (s ^ (1 - 1 / m) * (∫⁻ x, (U x - Ua x) ∂μ) ^ (1 / m) +
          eLpNorm U (ENNReal.ofReal (2 * m)) μ * μ {x | s < U x - Ua x} ^ (1 / (2 * m))) := by
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hp0 : ENNReal.ofReal m ≠ 0 := by simpa using hm0
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by simpa using hm
  have hpq : ENNReal.ofReal m ≤ ENNReal.ofReal (2 * m) := ENNReal.ofReal_le_ofReal (by linarith)
  have hexp : 1 / (ENNReal.ofReal m).toReal - 1 / (ENNReal.ofReal (2 * m)).toReal =
      1 / (2 * m) := by
    rw [ENNReal.toReal_ofReal hm0.le, ENNReal.toReal_ofReal (by linarith)]
    field_simp
    ring
  set R : α → ℝ≥0∞ := fun x => U x - Ua x with hRdef
  have hR : AEMeasurable R μ := hU.sub hUa
  set T : Set α := {x | s < R x} with hTdef
  have hT : NullMeasurableSet T μ := nullMeasurableSet_lt aemeasurable_const hR
  set F1 : α → ℝ≥0∞ := Sᶜ.indicator Ua
  set F2 : α → ℝ≥0∞ := S.indicator U
  set F3 : α → ℝ≥0∞ := fun x => min (R x) s
  set F4 : α → ℝ≥0∞ := T.indicator U
  have hpt : ∀ᵐ x ∂μ, U x ≤ ((F1 + F2) + (F3 + F4)) x := by
    filter_upwards [hUaU] with x hUaUx
    have hUx : U x = Ua x + R x := (add_tsub_cancel_of_le hUaUx).symm
    have h12 : Ua x ≤ F1 x + F2 x := by
      by_cases hx : x ∈ S
      · simp only [F1, F2, Set.indicator_of_mem hx, Set.indicator_of_notMem
          (show x ∉ Sᶜ from fun h => h hx), zero_add]
        exact hUaUx
      · simp only [F1, Set.indicator_of_mem (show x ∈ Sᶜ from hx)]
        exact le_self_add
    have h34 : R x ≤ F3 x + F4 x := by
      by_cases hx : x ∈ T
      · simp only [F4, Set.indicator_of_mem hx]
        exact le_trans tsub_le_self le_add_self
      · have hle : R x ≤ s := not_lt.mp hx
        simp only [F3, min_eq_left hle]
        exact le_self_add
    rw [hUx]
    simpa only [Pi.add_apply] using add_le_add h12 h34
  have hF1 : eLpNorm F1 (ENNReal.ofReal m) μ ≤ eLpNorm H (ENNReal.ofReal m) μ + B := by
    calc eLpNorm F1 (ENNReal.ofReal m) μ
        ≤ eLpNorm (H + fun _ => B) (ENNReal.ofReal m) μ := by
          refine eLpNorm_mono_eNorm_ae (hUa.indicator hS.compl).aestronglyMeasurable ?_
          filter_upwards [hgood] with x hx
          simp only [eNorm_eq_self, Pi.add_apply]
          by_cases hxS : x ∈ S
          · simp [F1, Set.indicator_of_notMem (show x ∉ Sᶜ from fun h => h hxS)]
          · simp only [F1, Set.indicator_of_mem (show x ∈ Sᶜ from hxS)]
            exact hx hxS
      _ ≤ eLpNorm H (ENNReal.ofReal m) μ + eLpNorm (fun _ => B) (ENNReal.ofReal m) μ :=
          eLpNorm_add_le hp1
      _ = eLpNorm H (ENNReal.ofReal m) μ + B := by
          rw [eLpNorm_const' B hp0 ENNReal.ofReal_ne_top]
          simp [measure_univ]
  have hF2 : eLpNorm F2 (ENNReal.ofReal m) μ ≤
      eLpNorm U (ENNReal.ofReal (2 * m)) μ * μ S ^ (1 / (2 * m)) := by
    have := eLpNorm_indicator_le_mul hU hS.nullMeasurableSet hpq (μ := μ)
    rwa [hexp] at this
  have hF4 : eLpNorm F4 (ENNReal.ofReal m) μ ≤
      eLpNorm U (ENNReal.ofReal (2 * m)) μ * μ T ^ (1 / (2 * m)) := by
    have := eLpNorm_indicator_le_mul hU hT hpq (μ := μ)
    rwa [hexp] at this
  have hF3 : eLpNorm F3 (ENNReal.ofReal m) μ ≤
      s ^ (1 - 1 / m) * (∫⁻ x, R x ∂μ) ^ (1 / m) :=
    eLpNorm_min_le hR hs hm
  calc eLpNorm U (ENNReal.ofReal m) μ
      ≤ eLpNorm ((F1 + F2) + (F3 + F4)) (ENNReal.ofReal m) μ := by
        refine eLpNorm_mono_eNorm_ae hU.aestronglyMeasurable ?_
        filter_upwards [hpt] with x hx
        simpa only [eNorm_eq_self] using hx
    _ ≤ eLpNorm (F1 + F2) (ENNReal.ofReal m) μ + eLpNorm (F3 + F4) (ENNReal.ofReal m) μ :=
        eLpNorm_add_le hp1
    _ ≤ (eLpNorm F1 (ENNReal.ofReal m) μ + eLpNorm F2 (ENNReal.ofReal m) μ) +
          (eLpNorm F3 (ENNReal.ofReal m) μ + eLpNorm F4 (ENNReal.ofReal m) μ) :=
        add_le_add (eLpNorm_add_le hp1) (eLpNorm_add_le hp1)
    _ ≤ _ := add_le_add (add_le_add hF1 hF2) (add_le_add hF3 hF4)

/-- Every function of a rooted shape is a.e.-measurable for the rooted law (a countable sum of
point masses on a space with measurable singletons). -/
theorem aemeasurable_rootedLaw (L : ℕ) (β : ℝ≥0)
    (f : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) : AEMeasurable f (rootedLaw L β) := by
  unfold rootedLaw
  rw [aemeasurable_sum_measure_iff]
  intro q
  refine AEMeasurable.smul_measure ?_ _
  refine ⟨fun _ => f ((q.1 : Set (Fin 6 → ℤ)), q.2), measurable_const, ?_⟩
  rw [Filter.EventuallyEq, ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-! ### The truncated rate and the omitted part -/

/-- `E_y H_g(K_i^C, w) = ∑_v τ_y^C(i, v) g(v - w)`: the inner sum of the exploration rate is the
mean tested sum of the cluster of `i` off `C`. -/
theorem lintegral_testedSum_clusterOff (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (C : Finset (Fin 6 → ℤ)) (i w : Fin 6 → ℤ) :
    ∫⁻ ω, testedSum g (clusterOff C ω i) w ∂percolationMeasure L βy =
      ∑' v, twoPointOff L βy C i v * g (v - w) := by
  have h : ∀ ω, testedSum g (clusterOff C ω i) w =
      ∑' v, {ω' | v ∈ clusterOff C ω' i}.indicator (fun _ => g (v - w)) ω := by
    intro ω
    unfold testedSum
    rw [tsum_subtype (clusterOff C ω i) (fun v => g (v - w))]
    congr 1
  simp_rw [h]
  rw [lintegral_tsum fun v =>
    aemeasurable_const.indicator (Auxiliary257.measurableSet_mem_clusterOff C i v)]
  congr 1
  ext v
  rw [lintegral_indicator_const (Auxiliary257.measurableSet_mem_clusterOff C i v), mul_comm]
  rfl

/-- The tested sum of the cluster of `i` off `C` is measurable in the configuration. -/
theorem measurable_testedSum_clusterOff (g : (Fin 6 → ℤ) → ℝ≥0∞) (C : Finset (Fin 6 → ℤ))
    (i w : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => testedSum g (clusterOff C ω i) w := by
  have h : (fun ω : Bond → Bool => testedSum g (clusterOff C ω i) w) = fun ω =>
      ∑' v, {ω' | v ∈ clusterOff C ω' i}.indicator (fun _ => g (v - w)) ω := by
    funext ω
    unfold testedSum
    rw [tsum_subtype (clusterOff C ω i) (fun v => g (v - w))]
    congr 1
  rw [h]
  exact Measurable.tsum fun v =>
    measurable_const.indicator (Auxiliary257.measurableSet_mem_clusterOff C i v)

/-- The truncated exploration rate `Υ_y^a`: the rate with `H_g` truncated at `a`. -/
noncomputable def truncRate (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  finLift (fun C : Finset (Fin 6 → ℤ) =>
    ∑' i : {i : Fin 6 → ℤ // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
      ∫⁻ ω, min (testedSum g (clusterOff C ω i) w) a ∂percolationMeasure L βy) C

/-- The omitted part `Υ_y - Υ_y^a`, written as the rate of the excess `H_g - min H_g a`. -/
noncomputable def omitRate (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  finLift (fun C : Finset (Fin 6 → ℤ) =>
    ∑' i : {i : Fin 6 → ℤ // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
      ∫⁻ ω, (testedSum g (clusterOff C ω i) w - min (testedSum g (clusterOff C ω i) w) a)
        ∂percolationMeasure L βy) C

/-- The exploration rate as the rate of the mean tested sum. -/
theorem explorationRate_eq (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    explorationRate L βy g C w = finLift (fun C : Finset (Fin 6 → ℤ) =>
      ∑' i : {i : Fin 6 → ℤ // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
        ∫⁻ ω, testedSum g (clusterOff C ω i) w ∂percolationMeasure L βy) C := by
  unfold explorationRate
  simp_rw [lintegral_testedSum_clusterOff]

/-- `Υ_y^a ≤ Υ_y`. -/
theorem truncRate_le (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    truncRate L βy g a C w ≤ explorationRate L βy g C w := by
  rw [explorationRate_eq]
  unfold truncRate finLift
  split_ifs with hC
  · refine tsum_le_tsum fun i => ?_
    gcongr with ω
    exact min_le_left _ _
  · exact le_rfl

/-- `Υ_y ≤ Υ_y^a + (omitted part)`. -/
theorem explorationRate_le_trunc_add_omit (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (a : ℝ≥0∞) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    explorationRate L βy g C w ≤ truncRate L βy g a C w + omitRate L βy g a C w := by
  rw [explorationRate_eq]
  unfold truncRate omitRate finLift
  split_ifs with hC
  · rw [← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_add]
    gcongr
    rw [← lintegral_add_left
      ((measurable_testedSum_clusterOff g hC.toFinset i w).min measurable_const)]
    refine lintegral_mono fun ω => ?_
    rw [add_tsub_cancel_of_le (min_le_left _ _)]
  · simp

/-- The omitted part is bounded by the `(k+1)`th moment rate over `a^k`. -/
theorem omitRate_le (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (hat : a ≠ ⊤) (k : ℕ) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    omitRate L βy g a C w ≤
      finLift (fun C : Finset (Fin 6 → ℤ) =>
        ∑' i : {i : Fin 6 → ℤ // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          ∫⁻ ω, testedSum g (clusterOff C ω i) w ^ (k + 1) ∂percolationMeasure L βy) C /
        a ^ k := by
  have hc : (a ^ k)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ ha0)
  unfold omitRate finLift
  split_ifs with hC
  · rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i => ?_
    rw [mul_assoc, ← lintegral_mul_const' _ _ hc]
    gcongr with ω
    rw [← div_eq_mul_inv]
    exact sub_min_le_pow_div ha0 hat k
  · simp

/-- Mean of the omitted part: `Ẽ(Υ_y - Υ_y^a) ≤ Λ χ M_g^n / a^(n-1)` once the second test hypothesis
holds, here in the form `∫ omitRate ≤ (moment rate mean) / a^k`. -/
theorem lintegral_omitRate_le {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (F : β → Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (k : ℕ) :
    ∫⁻ p, omitRate L βy g a (F p).1 (F p).2 ∂μ ≤
      (∫⁻ p, finLift (fun C : Finset (Fin 6 → ℤ) =>
        ∑' i : {i : Fin 6 → ℤ // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          ∫⁻ ω, testedSum g (clusterOff C ω i) (F p).2 ^ (k + 1) ∂percolationMeasure L βy)
            (F p).1 ∂μ) / a ^ k := by
  have hc : (a ^ k)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ ha0)
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ hc]
  refine lintegral_mono fun p => ?_
  rw [← div_eq_mul_inv]
  exact omitRate_le L βy g ha0 hat k _ _

end Auxiliary2561

end Z6
