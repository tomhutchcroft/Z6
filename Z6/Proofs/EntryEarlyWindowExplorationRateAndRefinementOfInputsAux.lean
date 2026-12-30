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
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.AttachmentRateVolumeShellTail
import Z6.Concentration.FirstEdge

/-!
# Early-window exploration: window facts and the crude kernel bound

On the early window `s₀/32 - K' log(1/j) ≤ t ≤ s₀` the time is large, so `β ≥ 1/2`, `χ ≥ 1` and `ξ
> 0`. With the coarse inputs also `β ≤ 2` and `V ≥ 1/16`.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2622

/-- The early window with lookback `Klook`. -/
def Win (Klook : ℝ) (L : ℕ) (β : ℝ≥0) : Prop :=
  (β : ℝ≥0∞) < criticalIntensity L ∧
    entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β ∧ flowTime L β ≤ entryS0 L

theorem log_one_div_entryJ (L : ℕ) : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
  rw [entryJ, one_div, inv_inv]

/-- For large `L` the lower end of the window exceeds `max (Cb R) 1` and `log(1/j) ≥ 1`. -/
theorem window_large (Klook Cb : ℝ) (hK : 0 ≤ Klook) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      1 ≤ Real.log (1 / entryJ L) ∧
      Cb * entryR L + 1 ≤ entryS0 L / 32 - Klook * Real.log (1 / entryJ L) := by
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1
    (tendsto_log_rangeCount.eventually_ge_atTop (32 * (Klook + |Cb| + 2)))
  refine ⟨max L₁ 1, le_max_right _ _, fun L hL => ?_⟩
  have hx := hL₁ L ((le_max_left _ _).trans hL)
  rw [log_one_div_entryJ, entryS0_eq, entryR_eq]
  set x := Real.log (rangeCount L)
  have hab : 0 ≤ |Cb| := abs_nonneg Cb
  have hcb : Cb * (1 + x) ≤ |Cb| * (1 + x) :=
    mul_le_mul_of_nonneg_right (le_abs_self Cb) (by nlinarith)
  refine ⟨by nlinarith, ?_⟩
  nlinarith

theorem half_le_of_one_le_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (ht : 1 ≤ flowTime L β) : (1 / 2 : ℝ) ≤ β := by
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

/-- The coarse inputs used here: `G ≥ 1/2` and `λ ≥ c j` on the coarse interval. -/
def CoarseFacts : Prop :=
  ∃ Cb' c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∀ β : ℝ≥0,
    (β : ℝ≥0∞) < criticalIntensity L →
    Cb' * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    1 / 2 ≤ flowG L β ∧ c * entryJ L ≤ flowLambda L β

theorem window_facts (Klook : ℝ) (hK : 0 ≤ Klook) (hco : CoarseFacts) :
    ∃ c > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, Win Klook L β →
      1 ≤ L ∧ 0 < entryJ L ∧ entryJ L ≤ 1 ∧ 1 ≤ Real.log (1 / entryJ L) ∧
      (1 / 2 : ℝ) ≤ β ∧ (β : ℝ) ≤ 2 ∧ 1 ≤ chiReal L β ∧ 0 < corrLength L β ∧
      1 / 2 ≤ flowG L β ∧ 1 / 16 ≤ flowV L β ∧ c * entryJ L ≤ flowLambda L β ∧
      0 < flowLambda L β := by
  obtain ⟨Cb', c, hc, L₁, hco⟩ := hco
  obtain ⟨L₂, hL₂1, hL₂⟩ := window_large Klook |Cb'| hK
  refine ⟨c, hc, max L₁ L₂, le_max_of_le_right hL₂1, ?_⟩
  intro L hL β ⟨hβ, hlow, hup⟩
  have hL1 : 1 ≤ L := hL₂1.trans ((le_max_right _ _).trans hL)
  obtain ⟨hH, hwin⟩ := hL₂ L ((le_max_right _ _).trans hL)
  have hR := one_le_entryR hL1
  have hcb : Cb' * entryR L ≤ |Cb'| * entryR L :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have habs : 0 ≤ |Cb'| * entryR L := mul_nonneg (abs_nonneg _) (by linarith)
  have ht1 : 1 ≤ flowTime L β := by linarith
  have htb : Cb' * entryR L ≤ flowTime L β := by linarith
  have hj := entryJ_pos hL1
  have hj1 : entryJ L ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have : Real.log (1 / entryJ L) < 0 :=
      Real.log_neg (by positivity) (by rw [div_lt_one hj]; exact h)
    linarith
  have hhalf := half_le_of_one_le_time hL1 ht1
  obtain ⟨hχ, hlam, hξ, -⟩ := Auxiliary269.stopped_facts hL1 hβ hhalf
  have hχ1 : 1 ≤ chiReal L β := by
    have h : 1 ≤ Real.log (chiReal L β) := ht1
    have := Real.add_one_le_exp (Real.log (chiReal L β))
    rw [Real.exp_log hχ] at this
    linarith
  obtain ⟨hG, hcl⟩ := hco L ((le_max_left _ _).trans hL) β hβ htb hup
  obtain ⟨hG0, -, hV0, hV1⟩ := flowG_flowV_bounds hL1 hβ
  have hB := beta_le_flowB hL1 hβ
  rw [flowB, le_div_iff₀ hG0] at hB
  have hsq : Real.sqrt (flowV L β) ≤ 1 := Real.sqrt_le_one.mpr hV1
  have hβ2 : (β : ℝ) ≤ 2 := by nlinarith
  have hV : 1 / 16 ≤ flowV L β := by
    have h4 : 1 / 4 ≤ Real.sqrt (flowV L β) := by nlinarith
    have := Real.sq_sqrt hV0.le
    nlinarith
  exact ⟨hL1, hj, hj1, hH, hhalf, hβ2, hχ1, hξ, hG, hV, hcl, hlam⟩

theorem rpow_le_one_add {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (he1 : e ≤ 1) :
    x ^ e ≤ 1 + x := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h he
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le he1
    rw [Real.rpow_one] at this
    linarith

noncomputable def atom (L : ℕ) (β : ℝ≥0) : (Fin 6 → ℤ) → ℝ :=
  fun x => if x = 0 then (chiReal L β)⁻¹ else 0

theorem scaledNorm_atom {L : ℕ} {β : ℝ≥0} (hχ : 0 < chiReal L β) {r : ℝ} (hr : 0 < r) :
    scaledNorm L β (ENNReal.ofReal r) (atom L β) =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - 1 / r)) * (chiReal L β)⁻¹) := by
  have hrp : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  rw [scaledNorm, eLpNorm_count_eq_tsum (by simpa using hr) ENNReal.ofReal_ne_top, hrp]
  have : ∑' x, ‖atom L β x‖ₑ ^ r = ENNReal.ofReal ((chiReal L β)⁻¹) ^ r := by
    rw [tsum_eq_single (0 : Fin 6 → ℤ)]
    · simp only [atom, ite_true, Real.eNorm_eq_ofReal (inv_nonneg.2 hχ.le)]
    · intro x hx
      simp [atom, hx, ENNReal.zero_rpow_of_pos hr]
  rw [this, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one, one_div,
    ENNReal.ofReal_mul (Real.rpow_nonneg (corrLength_nonneg L β) _)]

theorem mu_scaled_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hχ1 : 1 ≤ chiReal L β) (hβ2 : (β : ℝ) ≤ 2)
    {c j Cw : ℝ} (hc : 0 < c) (hj : 0 < j) (hj1 : j ≤ 1) (hcl : c * j ≤ flowLambda L β)
    (hlam : flowLambda L β =
      continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)))
    (hCw : 0 ≤ Cw)
    (hw : latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ^ 3 ≤
        ENNReal.ofReal (Cw / j))
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 3 / 2) :
    scaledNorm L β (ENNReal.ofReal r) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal (((1 + continuumC4 / c) +
        2 * (r * (1 / (r - 1) + 1 / (3 / 2 - r))) ^ (1 / r) * (1 + Cw)) / j) := by
  have hr0 : 0 < r := by linarith
  set e := 1 - 1 / r with he
  have he0 : 0 < e := by
    have : 1 / r < 1 := by rw [div_lt_one hr0]; exact hr1
    linarith
  have he3 : 3 * e ≤ 1 := by
    have : 2 / 3 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    linarith
  have hχ : 0 < chiReal L β := by linarith
  obtain ⟨hF0, hFs, hFm⟩ := Auxiliary336.conv_props hβ
  set F : (Fin 6 → ℤ) → ℝ := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
    with hF
  set N := latticeWeakNorm L β (3 / 2) F with hN
  set C := r * (1 / (r - 1) + 1 / (3 / 2 - r)) with hC
  have hC0 : 0 ≤ C := by
    have : 0 < 3 / 2 - r := by linarith
    have : 0 < r - 1 := by linarith
    positivity
  have hSF := Auxiliary336.scaledNorm_le_weak hξ F hF0 hFs hFm hr1 hr2
  -- pointwise first-edge bound
  have hpt : ∀ x, ‖normalizedTwoPoint L β x‖ ≤ ‖atom L β x + (β : ℝ) * F x‖ := by
    intro x
    have hχ' : 0 ≤ (chiReal L β)⁻¹ := inv_nonneg.2 hχ.le
    have h1 : 0 ≤ atom L β x := by unfold atom; split_ifs <;> simp [hχ']
    rw [Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β x),
      Real.norm_of_nonneg (add_nonneg h1 (mul_nonneg β.coe_nonneg (hF0 x)))]
    have := first_edge_bound L β x
    simpa [atom] using this
  have hmono : scaledNorm L β (ENNReal.ofReal r) (normalizedTwoPoint L β) ≤
      scaledNorm L β (ENNReal.ofReal r) (fun x => atom L β x + (β : ℝ) * F x) := by
    unfold scaledNorm
    gcongr
    exact eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable hpt
  have hadd : scaledNorm L β (ENNReal.ofReal r) (fun x => atom L β x + (β : ℝ) * F x) ≤
      scaledNorm L β (ENNReal.ofReal r) (atom L β) +
        ENNReal.ofReal (β : ℝ) * scaledNorm L β (ENNReal.ofReal r) F := by
    unfold scaledNorm
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le
    have h3 : eLpNorm (fun x => atom L β x + (β : ℝ) * F x) (ENNReal.ofReal r)
        Measure.count ≤ eLpNorm (atom L β) (ENNReal.ofReal r) Measure.count +
          eLpNorm (fun x => (β : ℝ) * F x) (ENNReal.ofReal r) Measure.count :=
      eLpNorm_add_le (f := atom L β) (g := fun x => (β : ℝ) * F x)
        (μ := Measure.count) h1
    have h2 : eLpNorm (fun x => (β : ℝ) * F x) (ENNReal.ofReal r) Measure.count =
        ENNReal.ofReal (β : ℝ) * eLpNorm F (ENNReal.ofReal r) Measure.count := by
      have := eLpNorm_const_smul (μ := (Measure.count : Measure (Fin 6 → ℤ)))
        (p := ENNReal.ofReal r) (β : ℝ) F
      rw [show (fun x => (β : ℝ) * F x) = (β : ℝ) • F from rfl, this,
        Real.eNorm_eq_ofReal β.coe_nonneg]
    rw [h2] at h3
    calc _ ≤ ENNReal.ofReal (corrLength L β ^ (6 * (1 - (ENNReal.ofReal r).toReal⁻¹))) *
          (eLpNorm (atom L β) (ENNReal.ofReal r) Measure.count +
            ENNReal.ofReal (β : ℝ) * eLpNorm F (ENNReal.ofReal r) Measure.count) := by gcongr
      _ = _ := by rw [mul_add, mul_left_comm]
  have hatom : scaledNorm L β (ENNReal.ofReal r) (atom L β) ≤
      ENNReal.ofReal ((1 + continuumC4 / c) / j) := by
    rw [scaledNorm_atom hχ hr0, ← he]
    apply ENNReal.ofReal_le_ofReal
    have hz := Auxiliary293.zetaReal_le_sq hβ
    have hz0 : 0 ≤ zetaReal L β :=
      (zero_lt_one.trans_le (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))).le
    have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
    have hlampos : 0 < flowLambda L β := lt_of_lt_of_le (by positivity) hcl
    have hξ6 : corrLength L β ^ 6 ≤ continuumC4 * chiReal L β ^ 3 / (c * j) := by
      have h6 : corrLength L β ^ 6 * flowLambda L β ≤ continuumC4 * chiReal L β ^ 3 := by
        rw [hlam]
        have hx6 : 0 < corrLength L β ^ 6 := by positivity
        rw [show corrLength L β ^ 6 * (continuumC4 * (zetaReal L β ^ 2 /
            (chiReal L β * corrLength L β ^ 6))) = continuumC4 * zetaReal L β ^ 2 / chiReal L β by
          field_simp]
        rw [div_le_iff₀ hχ]
        have : zetaReal L β ^ 2 ≤ (chiReal L β ^ 2) ^ 2 := pow_le_pow_left₀ hz0 hz 2
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      calc corrLength L β ^ 6 * (c * j) ≤ corrLength L β ^ 6 * flowLambda L β :=
            mul_le_mul_of_nonneg_left hcl (by positivity)
        _ ≤ _ := h6
    have hpinv : 0 < e := he0
    have hpinv1 : e ≤ 1 := by linarith
    have hrw : corrLength L β ^ (6 * e) = (corrLength L β ^ 6) ^ e := by
      rw [show (6 : ℝ) * e = (6 : ℕ) * e by norm_num, Real.rpow_mul hξ.le,
        Real.rpow_natCast]
    rw [hrw]
    have hstep1 : (corrLength L β ^ 6) ^ e ≤
        (continuumC4 * chiReal L β ^ 3 / (c * j)) ^ e :=
      Real.rpow_le_rpow (by positivity) hξ6 hpinv.le
    have hsplit : (continuumC4 * chiReal L β ^ 3 / (c * j)) ^ e =
        (continuumC4 / (c * j)) ^ e * (chiReal L β ^ 3) ^ e := by
      rw [show continuumC4 * chiReal L β ^ 3 / (c * j) =
        continuumC4 / (c * j) * chiReal L β ^ 3 by ring]
      exact Real.mul_rpow (by positivity) (by positivity)
    have hχp : (chiReal L β ^ 3) ^ e ≤ chiReal L β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hχ.le]
      calc chiReal L β ^ ((3 : ℕ) * e) ≤ chiReal L β ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hχ1 (by
              push_cast; linarith)
        _ = chiReal L β := Real.rpow_one _
    have hA := rpow_le_one_add (x := continuumC4 / (c * j)) (by positivity) hpinv.le hpinv1
    have hj1' : (1 + continuumC4 / (c * j)) ≤ (1 + continuumC4 / c) / j := by
      have he : (1 + continuumC4 / c) / j = 1 / j + continuumC4 / (c * j) := by
        field_simp
      rw [he]
      have : 1 ≤ 1 / j := by rw [le_div_iff₀ hj]; linarith
      linarith
    have hchain : (corrLength L β ^ 6) ^ e ≤
        (continuumC4 / (c * j)) ^ e * chiReal L β :=
      hstep1.trans (hsplit.le.trans (mul_le_mul_of_nonneg_left hχp (by positivity)))
    calc (corrLength L β ^ 6) ^ e * (chiReal L β)⁻¹
        ≤ (continuumC4 / (c * j)) ^ e * chiReal L β * (chiReal L β)⁻¹ :=
          mul_le_mul_of_nonneg_right hchain (inv_nonneg.2 hχ.le)
      _ = (continuumC4 / (c * j)) ^ e := by field_simp
      _ ≤ _ := hA.trans hj1'
  have hNe : N ^ (3 * e) ≤ ENNReal.ofReal ((1 + Cw) / j) := by
    rw [show (3 : ℝ) * e = ((3 : ℕ) : ℝ) * e by norm_num, ENNReal.rpow_mul,
      ENNReal.rpow_natCast]
    calc (N ^ 3) ^ e ≤ (ENNReal.ofReal (Cw / j)) ^ e := ENNReal.rpow_le_rpow hw he0.le
      _ = ENNReal.ofReal ((Cw / j) ^ e) := ENNReal.ofReal_rpow_of_nonneg (by positivity) he0.le
      _ ≤ ENNReal.ofReal ((1 + Cw) / j) := by
        apply ENNReal.ofReal_le_ofReal
        refine (rpow_le_one_add (by positivity) he0.le (by linarith)).trans ?_
        have h1 : (1 + Cw) / j = 1 / j + Cw / j := by field_simp
        rw [h1]
        have : 1 ≤ 1 / j := by rw [le_div_iff₀ hj]; linarith
        linarith
  have hSF' : scaledNorm L β (ENNReal.ofReal r) F ≤
      ENNReal.ofReal (C ^ (1 / r)) * ENNReal.ofReal ((1 + Cw) / j) :=
    hSF.trans (mul_le_mul' le_rfl hNe)
  refine hmono.trans (hadd.trans ?_)
  calc scaledNorm L β (ENNReal.ofReal r) (atom L β) +
        ENNReal.ofReal (β : ℝ) * scaledNorm L β (ENNReal.ofReal r) F
      ≤ ENNReal.ofReal ((1 + continuumC4 / c) / j) +
        ENNReal.ofReal 2 * (ENNReal.ofReal (C ^ (1 / r)) * ENNReal.ofReal ((1 + Cw) / j)) :=
        add_le_add hatom (mul_le_mul' (ENNReal.ofReal_le_ofReal hβ2) hSF')
    _ = _ := by
      have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC0 _), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The early late-Fourier input at a fixed lookback. -/
def T3Prop (Klook : ℝ) : Prop :=
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / entryJ L)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / entryJ L)) ^ 4)

/-- The early tree-norm input at a fixed lookback. -/
def T6Prop (Klook : ℝ) : Prop :=
    ∀ (m : ℝ) (_hm : 1 ≤ m) (q₀ : ℝ) (_hq₀ : 2 < q₀) (_hq₄ : q₀ ≤ 4),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)

/-- `log(1/j)⁴ ≤ 24/j` for `0 < j ≤ 1`. -/
theorem log_pow_four_le {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    Real.log (1 / d) ^ 4 ≤ 24 / d := by
  have hd' : 1 ≤ 1 / d := (le_div_iff₀ hd).mpr (by simpa using hd₁)
  have hpow := Real.pow_div_factorial_le_exp (Real.log (1 / d)) (Real.log_nonneg hd') 4
  rw [Real.exp_log (by positivity)] at hpow
  norm_num [Nat.factorial] at hpow
  rw [one_div, Real.log_inv, neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul,
    div_eq_mul_inv]
  linarith

end Auxiliary2622
end Z6
