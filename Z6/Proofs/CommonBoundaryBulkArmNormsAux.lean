module

public import Mathlib
public import Z6.Foundations.TwoPoint
public import Z6.Defs.Sec2
public import Z6.Foundations.FlowVariables
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import Z6.Proofs.DyadicSpatialRowRateOfInputsAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Spatial.ConditionalSecondHighDerivativeAux

/-!
# Analytic tools for the common-boundary bulk arm norms

Minkowski's inequality for a mixture of nonnegative series, Hölder for the scaled norms of a
product, the scaled norms of the marked kernel at another scale, and exponent arithmetic.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2526

/-- A finite sum of lower integrals is at most the lower integral of the sum. -/
theorem sum_lintegral_le {X : Type*} {μ : Measure ℝ} (s : Finset X) (g : X → ℝ → ℝ≥0∞) :
    ∑ x ∈ s, ∫⁻ v, g x v ∂μ ≤ ∫⁻ v, ∑ x ∈ s, g x v ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc ∫⁻ v, g a v ∂μ + ∑ x ∈ s, ∫⁻ v, g x v ∂μ
        ≤ ∫⁻ v, g a v ∂μ + ∫⁻ v, ∑ x ∈ s, g x v ∂μ := add_le_add le_rfl ih
      _ ≤ ∫⁻ v, (g a v + ∑ x ∈ s, g x v) ∂μ :=
          le_lintegral_add (fun v => g a v) (fun v => ∑ x ∈ s, g x v)
      _ = ∫⁻ v, ∑ x ∈ insert a s, g x v ∂μ := by
          congr 1
          funext v
          rw [Finset.sum_insert ha]

/-- **Minkowski's integral inequality** for nonnegative series: the `ℓ^p` norm of a mixture is
at most the mixture of the `ℓ^p` norms. No measurability is needed in the mixing variable. -/
theorem mink {X : Type*} {μ : Measure ℝ} (f : ℝ → X → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p)
    (hF : ∀ x, ∫⁻ v, f v x ∂μ ≠ ⊤) :
    (∑' x, (∫⁻ v, f v x ∂μ) ^ p) ^ (1 / p) ≤ ∫⁻ v, (∑' x, f v x ^ p) ^ (1 / p) ∂μ := by
  set F := fun x => ∫⁻ v, f v x ∂μ with hFdef
  set I := ∫⁻ v, (∑' x, f v x ^ p) ^ (1 / p) ∂μ with hI
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  suffices h : ∀ s : Finset X, ∑ x ∈ s, F x ^ p ≤ I ^ p by
    have ht : ∑' x, F x ^ p ≤ I ^ p := CompleteLattice.summable.tsum_le_of_sum_le h
    calc (∑' x, F x ^ p) ^ (1 / p) ≤ (I ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow ht (by positivity)
      _ = I := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  intro s
  rcases hp.eq_or_lt with h1 | h1
  · subst h1
    simp only [hI, ENNReal.rpow_one, div_one]
    calc ∑ x ∈ s, F x ≤ ∫⁻ v, ∑ x ∈ s, f v x ∂μ := sum_lintegral_le s (fun x v => f v x)
      _ ≤ ∫⁻ v, ∑' x, f v x ∂μ := lintegral_mono fun v => sum_le_tsum s
  · set q := Real.conjExponent p with hq
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent h1
    have hq0 : 0 < q := hpq.symm.pos
    have hpq1 : (p - 1) * q = p := by
      rw [hq, Real.conjExponent]
      field_simp [(sub_pos.2 h1).ne']
    have hsum1 : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
    set a := ∑ x ∈ s, F x ^ p with ha
    have hFp : ∀ x, F x ^ p = F x ^ (p - 1) * F x := by
      intro x
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    have hFtop : ∀ x, F x ^ (p - 1) ≠ ⊤ := fun x =>
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (hF x)
    have hatop : a ^ (1 / q) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.sum_ne_top.2 fun x _ => ENNReal.rpow_ne_top_of_nonneg hp0.le (hF x))
    have key : a ≤ a ^ (1 / q) * I := by
      calc a = ∑ x ∈ s, ∫⁻ v, F x ^ (p - 1) * f v x ∂μ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hFp x, lintegral_const_mul' _ _ (hFtop x)]
        _ ≤ ∫⁻ v, ∑ x ∈ s, F x ^ (p - 1) * f v x ∂μ :=
            sum_lintegral_le s (fun x v => F x ^ (p - 1) * f v x)
        _ ≤ ∫⁻ v, a ^ (1 / q) * (∑' x, f v x ^ p) ^ (1 / p) ∂μ := by
            refine lintegral_mono fun v => ?_
            refine (ENNReal.inner_le_Lp_mul_Lq s (fun x => F x ^ (p - 1)) (fun x => f v x)
              hpq.symm).trans ?_
            gcongr
            · refine le_of_eq ?_
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← ENNReal.rpow_mul, hpq1]
            · exact sum_le_tsum s
        _ = a ^ (1 / q) * I := lintegral_const_mul' _ _ hatop
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0]; exact zero_le
    have hsplit : a = a ^ (1 / p) * a ^ (1 / q) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum1,
        ENNReal.rpow_one]
    have hane : a ^ (1 / q) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      push Not
      exact ⟨fun h => absurd h h0, fun _ => by positivity⟩
    have h2 : a ^ (1 / p) ≤ I := by
      have h3 : a ^ (1 / p) * a ^ (1 / q) ≤ I * a ^ (1 / q) := by
        rw [← hsplit, mul_comm]; exact key
      exact (ENNReal.mul_le_mul_iff_left hane hatop).1 h3
    calc a = (a ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ I ^ p := ENNReal.rpow_le_rpow h2 hp0.le

/-- The scaled norm at a finite real exponent as a series. -/
theorem scaledNorm_eq_tsum (L : ℕ) (β : ℝ≥0) {p : ℝ} (hp : 0 < p) (g : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β (ENNReal.ofReal p) g =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - p⁻¹))) * (∑' x, ‖g x‖ₑ ^ p) ^ (1 / p) := by
  rw [scaledNorm, eLpNorm_count_eq_tsum (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]

/-- Scaled norms of a nonnegative multiple. -/
theorem scaledNorm_const_mul (L : ℕ) (β : ℝ≥0) (p : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c)
    (g : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β p (fun x => c * g x) = ENNReal.ofReal c * scaledNorm L β p g := by
  have e : (fun x => c * g x) = c • g := rfl
  rw [scaledNorm, scaledNorm, e, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  ring

/-- **Hölder** for the scaled norms of a product: `‖ξ⁶ f g‖_(r) ≤ ‖f‖_(p) ‖g‖_(s)`. -/
theorem holder_scaled (L : ℕ) (β : ℝ≥0) {p s r : ℝ≥0∞} [hT : ENNReal.HolderTriple p s r]
    (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) (f g : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β r (fun x => corrLength L β ^ 6 * f x * g x) ≤
      scaledNorm L β p f * scaledNorm L β s g := by
  have hξ := corrLength_nonneg L β
  have hinv : r⁻¹ = p⁻¹ + s⁻¹ := hT.inv_add_inv_eq_inv.symm
  have hpt : p⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hp)
  have hst : s⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hs)
  have hreal : r.toReal⁻¹ = p.toReal⁻¹ + s.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, hinv, ENNReal.toReal_add hpt hst, ENNReal.toReal_inv,
      ENNReal.toReal_inv]
  have h1 : 0 ≤ 6 * (1 - p.toReal⁻¹) := by linarith [toReal_inv_le_one hp]
  have h2 : 0 ≤ 6 * (1 - s.toReal⁻¹) := by linarith [toReal_inv_le_one hs]
  have hpow : ENNReal.ofReal (corrLength L β ^ (6 * (1 - r.toReal⁻¹))) *
      ENNReal.ofReal (corrLength L β ^ 6) =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
        ENNReal.ofReal (corrLength L β ^ (6 * (1 - s.toReal⁻¹))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hξ _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hξ _),
      ← Real.rpow_add_of_nonneg hξ h1 h2]
    have h6 : corrLength L β ^ 6 = corrLength L β ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h6]
    have hr0 : 0 ≤ 6 * (1 - r.toReal⁻¹) := by linarith [toReal_inv_le_one hr]
    rw [← Real.rpow_add_of_nonneg hξ hr0 (by norm_num)]
    congr 2
    rw [hreal]; ring
  have e : (fun x => corrLength L β ^ 6 * f x * g x) = (corrLength L β ^ 6) • (f • g) := by
    funext x; simp [smul_eq_mul, mul_assoc]
  rw [scaledNorm, scaledNorm, scaledNorm, e, eLpNorm_const_smul,
    Real.eNorm_eq_ofReal (pow_nonneg hξ 6)]
  calc ENNReal.ofReal (corrLength L β ^ (6 * (1 - r.toReal⁻¹))) *
        (ENNReal.ofReal (corrLength L β ^ 6) * eLpNorm (f • g) r Measure.count)
      ≤ ENNReal.ofReal (corrLength L β ^ (6 * (1 - r.toReal⁻¹))) *
        (ENNReal.ofReal (corrLength L β ^ 6) *
          (eLpNorm f p Measure.count * eLpNorm g s Measure.count)) := by
        gcongr
        exact eLpNorm_smul_le_mul_eLpNorm (measurable_of_countable _).aestronglyMeasurable
          (measurable_of_countable _).aestronglyMeasurable
    _ = _ := by
        rw [← mul_assoc, hpow]
        ring

/-- Hölder triples of positive real exponents. -/
theorem holderTriple_ofReal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) := by
  have hc : 0 < c := inv_pos.1 (h ▸ add_pos (inv_pos.2 ha) (inv_pos.2 hb))
  constructor
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (inv_pos.2 ha).le (inv_pos.2 hb).le, h]

/-- The Hölder triple `(p, ∞, p)`. -/
theorem holderTriple_top (p : ℝ≥0∞) : ENNReal.HolderTriple p ⊤ p := by
  constructor
  simp

/-- Young's exponent relation for positive real exponents. -/
theorem young_ofReal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 1 + c⁻¹ = a⁻¹ + b⁻¹) :
    1 + (ENNReal.ofReal c)⁻¹ = (ENNReal.ofReal a)⁻¹ + (ENNReal.ofReal b)⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (inv_pos.2 ha).le (inv_pos.2 hb).le,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (inv_pos.2 hc).le, h]

/-- Young's exponent relation with an infinite target exponent. -/
theorem young_top {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a⁻¹ + b⁻¹ = 1) :
    1 + (⊤ : ℝ≥0∞)⁻¹ = (ENNReal.ofReal a)⁻¹ + (ENNReal.ofReal b)⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_add (inv_pos.2 ha).le (inv_pos.2 hb).le, h, ENNReal.inv_top, add_zero,
    ENNReal.ofReal_one]

/-- Convolution with the step distribution does not increase the scaled norms. -/
theorem conv_scaled_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (h : (Fin 6 → ℤ) → ℝ) (hh : ∀ x, 0 ≤ h x) :
    scaledNorm L β r (fun z => ∑' y, interaction L y * h (z - y)) ≤ scaledNorm L β r h := by
  have := Auxiliary2102.scaledNorm_convJ_le hL β hr h hh
  convert this using 2
  funext z
  rw [Auxiliary2102.convJ_eq L h hh z, ENNReal.toReal_ofReal
    (tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y) (hh _))]

/-- Real part of the interpolation: `ξ^(6θ) (A/ξ_b⁶)^θ ≤ 3 (1 + A) v^(3/p - 3)` when
`ξ² v ≤ 2 ξ_b²` and `θ = 1 - 1/p ∈ [0, 1/2]`. -/
theorem interp_real {ξ ξb A v p : ℝ} (hξ : 0 ≤ ξ) (hb : 0 < ξb) (hA : 0 ≤ A) (hv : 0 < v)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hxi : ξ ^ 2 * v ≤ 2 * ξb ^ 2) :
    ξ ^ (6 * (1 - p⁻¹)) * (A / ξb ^ 6) ^ (1 - p⁻¹) ≤ 3 * (1 + A) * v ^ (3 / p - 3) := by
  set θ := 1 - p⁻¹ with hθ
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hθ0 : 0 ≤ θ := by
    have : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    linarith
  have hθ1 : θ ≤ 1 / 2 := by
    have : (1 / 2 : ℝ) ≤ p⁻¹ := by
      rw [one_div]; exact inv_anti₀ hp0 hp2
    linarith
  have h6 : ξ ^ (6 * θ) = (ξ ^ 6) ^ θ := by
    rw [Real.rpow_mul hξ]; norm_cast
  have hb6 : 0 < ξb ^ 6 := by positivity
  have hcube : ξ ^ 6 ≤ 8 * ξb ^ 6 / v ^ 3 := by
    have h2 : ξ ^ 2 ≤ 2 * ξb ^ 2 / v := (le_div_iff₀ hv).2 hxi
    have h3 := pow_le_pow_left₀ (sq_nonneg ξ) h2 3
    calc ξ ^ 6 = (ξ ^ 2) ^ 3 := by ring
      _ ≤ (2 * ξb ^ 2 / v) ^ 3 := h3
      _ = 8 * ξb ^ 6 / v ^ 3 := by field_simp; ring
  have hbase : ξ ^ 6 * (A / ξb ^ 6) ≤ 8 * A * (v ^ 3)⁻¹ := by
    calc ξ ^ 6 * (A / ξb ^ 6) ≤ 8 * ξb ^ 6 / v ^ 3 * (A / ξb ^ 6) :=
          mul_le_mul_of_nonneg_right hcube (div_nonneg hA hb6.le)
      _ = 8 * A * (v ^ 3)⁻¹ := by field_simp
  rw [h6, ← Real.mul_rpow (pow_nonneg hξ 6) (div_nonneg hA hb6.le)]
  calc (ξ ^ 6 * (A / ξb ^ 6)) ^ θ ≤ (8 * A * (v ^ 3)⁻¹) ^ θ :=
        Real.rpow_le_rpow (by positivity) hbase hθ0
    _ = 8 ^ θ * A ^ θ * ((v ^ 3)⁻¹) ^ θ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hA]
    _ ≤ 3 * (1 + A) * v ^ (3 / p - 3) := by
        have h8 : (8 : ℝ) ^ θ ≤ 3 := by
          calc (8 : ℝ) ^ θ ≤ 8 ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
            _ = Real.sqrt 8 := (Real.sqrt_eq_rpow 8).symm
            _ ≤ 3 := by
                rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hA' : A ^ θ ≤ 1 + A := by
          rcases le_total A 1 with h | h
          · linarith [Real.rpow_le_one hA h hθ0]
          · have := Real.rpow_le_rpow_of_exponent_le h (hθ1.trans (by norm_num) : θ ≤ 1)
            rw [Real.rpow_one] at this
            linarith
        have hv' : ((v ^ 3)⁻¹) ^ θ = v ^ (3 / p - 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hv.le, ← Real.rpow_mul hv.le]
          congr 1
          rw [hθ]; push_cast; ring
        rw [hv']
        have hvp : 0 ≤ v ^ (3 / p - 3) := Real.rpow_nonneg hv.le _
        have h8' : 0 ≤ (8 : ℝ) ^ θ := Real.rpow_nonneg (by norm_num) _
        have hA0 : 0 ≤ A ^ θ := Real.rpow_nonneg hA _
        gcongr

/-- Scaled norms of a probability kernel at a larger scale, by interpolating its mass and its
energy at its own scale: `‖q‖_(p) ≤ 3 (1 + A) v^(3/p - 3)` for `1 ≤ p ≤ 2`. -/
theorem q_scaled_le (L : ℕ) {β b : ℝ≥0} (q : (Fin 6 → ℤ) → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hs : Summable q) (h1 : ∑' x, q x = 1) {A v p : ℝ} (hA : 0 ≤ A) (hv : 0 < v)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hb : 0 < corrLength L b)
    (hxi : corrLength L β ^ 2 * v ≤ 2 * corrLength L b ^ 2)
    (h2 : ENNReal.ofReal (corrLength L b ^ 6) * ∑' x, ENNReal.ofReal (q x ^ 2) ≤
      ENNReal.ofReal A) :
    scaledNorm L β (ENNReal.ofReal p) q ≤ ENNReal.ofReal (3 * (1 + A) * v ^ (3 / p - 3)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  set a := fun x => ENNReal.ofReal (q x) with ha
  have hS1 : ∑' x, a x = 1 := by
    rw [ha, ← ENNReal.ofReal_tsum_of_nonneg hq0 hs, h1, ENNReal.ofReal_one]
  set S2 := ∑' x, ENNReal.ofReal (q x ^ 2) with hS2def
  have hb6 : 0 < corrLength L b ^ 6 := by positivity
  have hS2 : S2 ≤ ENNReal.ofReal (A / corrLength L b ^ 6) := by
    rw [ENNReal.ofReal_div_of_pos hb6, ENNReal.le_div_iff_mul_le
      (Or.inl (by simpa using hb6)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  have hpt : ∀ x, a x ^ p = a x ^ (2 - p) * ENNReal.ofReal (q x ^ 2) ^ (p - 1) := by
    intro x
    rw [ENNReal.ofReal_pow (hq0 x), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by push_cast; linarith)]
    congr 1
    push_cast; ring
  have hHold : ∑' x, a x ^ p ≤ S2 ^ (p - 1) := by
    have h3 := tsum_mul_rpow_three_le a (fun x => ENNReal.ofReal (q x ^ 2))
      (fun _ => (1 : ℝ≥0∞)) (α := 2 - p) (β := p - 1) (γ := 0) (by linarith) (by linarith)
      le_rfl (by ring)
    simp only [hS1, ENNReal.one_rpow, one_mul, ENNReal.rpow_zero, mul_one] at h3
    calc ∑' x, a x ^ p = ∑' x, a x ^ (2 - p) * ENNReal.ofReal (q x ^ 2) ^ (p - 1) :=
          tsum_congr hpt
      _ ≤ S2 ^ (p - 1) := h3
  have hθ : (p - 1) * (1 / p) = 1 - p⁻¹ := by field_simp
  have hθ0 : 0 ≤ 1 - p⁻¹ := by
    have : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    linarith
  have hnorm : (∑' x, ‖q x‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((A / corrLength L b ^ 6) ^ (1 - p⁻¹)) := by
    have e : ∑' x, ‖q x‖ₑ ^ p = ∑' x, a x ^ p := by
      refine tsum_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal (hq0 x)]
    rw [e, ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hA hb6.le) hθ0]
    calc (∑' x, a x ^ p) ^ (1 / p) ≤ (S2 ^ (p - 1)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hHold (by positivity)
      _ = S2 ^ (1 - p⁻¹) := by rw [← ENNReal.rpow_mul, hθ]
      _ ≤ _ := ENNReal.rpow_le_rpow hS2 hθ0
  rw [scaledNorm_eq_tsum L β hp0]
  calc ENNReal.ofReal (corrLength L β ^ (6 * (1 - p⁻¹))) * (∑' x, ‖q x‖ₑ ^ p) ^ (1 / p)
      ≤ ENNReal.ofReal (corrLength L β ^ (6 * (1 - p⁻¹))) *
          ENNReal.ofReal ((A / corrLength L b ^ 6) ^ (1 - p⁻¹)) := by gcongr
    _ = ENNReal.ofReal (corrLength L β ^ (6 * (1 - p⁻¹)) *
          (A / corrLength L b ^ 6) ^ (1 - p⁻¹)) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg (corrLength_nonneg L β) _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (interp_real (corrLength_nonneg L β) hb hA hv hp1 hp2 hxi)

/-- The step distribution has mass one. -/
theorem tsum_interaction {L : ℕ} (hL : 1 ≤ L) : ∑' x, interaction L x = 1 := by
  rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]

/-- A smoothed kernel of mass one is at most one. -/
theorem conv_le_one {L : ℕ} (hL : 1 ≤ L) (h : (Fin 6 → ℤ) → ℝ) (hh : ∀ x, 0 ≤ h x)
    (h1 : ∀ x, h x ≤ 1) (z : Fin 6 → ℤ) : ∑' y, interaction L y * h (z - y) ≤ 1 := by
  calc ∑' y, interaction L y * h (z - y) ≤ ∑' y, interaction L y := by
        refine Summable.tsum_le_tsum (fun y => ?_) ?_ (Bridge.summable_interaction L)
        · exact mul_le_of_le_one_right (Bridge.interaction_nonneg L y) (h1 _)
        · exact Summable.of_nonneg_of_le
            (fun y => mul_nonneg (Bridge.interaction_nonneg L y) (hh _))
            (fun y => mul_le_of_le_one_right (Bridge.interaction_nonneg L y) (h1 _))
            (Bridge.summable_interaction L)
    _ = 1 := tsum_interaction hL

/-- Minkowski for the scaled norm of a mixture over a set of the mixing variable. -/
theorem mix_scaled_le (L : ℕ) (β : ℝ≥0) {s : Set ℝ} (hs : MeasurableSet s) {p : ℝ} (hp : 1 ≤ p)
    (g : ℝ → (Fin 6 → ℤ) → ℝ) (G : ℝ → ℝ)
    (hF : ∀ x, ∫⁻ v in s, ENNReal.ofReal (g v x) ≠ ⊤)
    (hG : ∀ v ∈ s, scaledNorm L β (ENNReal.ofReal p) (g v) ≤ ENNReal.ofReal (G v)) :
    scaledNorm L β (ENNReal.ofReal p) (fun x => (∫⁻ v in s, ENNReal.ofReal (g v x)).toReal) ≤
      ∫⁻ v in s, ENNReal.ofReal (G v) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set c := ENNReal.ofReal (corrLength L β ^ (6 * (1 - p⁻¹)))
  rw [scaledNorm_eq_tsum L β hp0]
  have e : ∀ x, ‖(∫⁻ v in s, ENNReal.ofReal (g v x)).toReal‖ₑ =
      ∫⁻ v in s, ENNReal.ofReal (g v x) := fun x => by
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hF x)]
  simp_rw [e]
  have hm := mink (μ := volume.restrict s) (fun v x => ENNReal.ofReal (g v x)) hp hF
  calc c * (∑' x, (∫⁻ v in s, ENNReal.ofReal (g v x)) ^ p) ^ (1 / p)
      ≤ c * ∫⁻ v in s, (∑' x, ENNReal.ofReal (g v x) ^ p) ^ (1 / p) := by gcongr
    _ = ∫⁻ v in s, c * (∑' x, ENNReal.ofReal (g v x) ^ p) ^ (1 / p) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ v in s, ENNReal.ofReal (G v) := by
        refine setLIntegral_mono' hs fun v hv => ?_
        refine le_trans ?_ (hG v hv)
        rw [scaledNorm_eq_tsum L β hp0]
        gcongr with x
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- `∫_(v₀)^1 K/v dv = K log(1/v₀)`, as an upper bound for the lower integral. -/
theorem lintegral_inv_le {v₀ K : ℝ} (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1) (hK : 0 ≤ K) :
    ∫⁻ v in Set.Icc v₀ 1, ENNReal.ofReal (K / v) ≤ ENNReal.ofReal (K * Real.log (1 / v₀)) := by
  have hcont : ContinuousOn (fun v : ℝ => K / v) (Set.Icc v₀ 1) :=
    continuousOn_const.div continuousOn_id fun v hv => (hv₀.trans_le hv.1).ne'
  have hint : IntegrableOn (fun v : ℝ => K / v) (Set.Icc v₀ 1) :=
    hcont.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun v hv =>
      div_nonneg hK (hv₀.le.trans hv.1)))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv₁]
  have h0 : (0 : ℝ) ∉ Set.uIcc v₀ 1 := by
    rw [Set.uIcc_of_le hv₁]; exact fun h => (lt_irrefl 0) (hv₀.trans_le h.1)
  simp_rw [div_eq_mul_one_div K]
  rw [intervalIntegral.integral_const_mul, integral_one_div h0]

/-- On the window `d^k ≤ v ≤ 1`, `v^a ≤ d^(-k |a|)`. -/
theorem pow_window {d k v a : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hk : 0 ≤ k)
    (hv : d ^ k ≤ v) (hv1 : v ≤ 1) : v ^ a ≤ d ^ (-k * |a|) := by
  have hdk : 0 < d ^ k := Real.rpow_pos_of_pos hd k
  have hv0 : 0 < v := hdk.trans_le hv
  rcases le_total 0 a with ha | ha
  · exact (Real.rpow_le_one hv0.le hv1 ha).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by nlinarith [abs_nonneg a]))
  · calc v ^ a ≤ (d ^ k) ^ a := Real.rpow_le_rpow_of_nonpos hdk hv ha
      _ = d ^ (-k * |a|) := by
          rw [← Real.rpow_mul hd.le, abs_of_nonpos ha]; ring_nf

/-- `log(1/d)^5 ≤ (20/ε)^5 d^(-ε/4)`. -/
theorem log_pow_le {d ε : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hε : 0 < ε) :
    Real.log (1 / d) ^ 5 ≤ (20 / ε) ^ 5 * d ^ (-ε / 4) := by
  have hl0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have h := Real.log_le_rpow_div (x := 1 / d) (by positivity) (by positivity : 0 < ε / 20)
  have h' : Real.log (1 / d) ≤ 20 / ε * d ^ (-ε / 20) := by
    rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at h
    calc Real.log (1 / d) ≤ d ^ (-(ε / 20)) / (ε / 20) := by simpa [one_div] using h
      _ = 20 / ε * d ^ (-ε / 20) := by rw [neg_div]; field_simp
  calc Real.log (1 / d) ^ 5 ≤ (20 / ε * d ^ (-ε / 20)) ^ 5 := pow_le_pow_left₀ hl0 h' 5
    _ = (20 / ε) ^ 5 * d ^ (-ε / 4) := by
        rw [mul_pow, ← Real.rpow_natCast (d ^ (-ε / 20)), ← Real.rpow_mul hd.le]
        congr 2
        push_cast; ring

/-- The marked kernel is nonnegative. -/
theorem markedKernel_nonneg (L : ℕ) (b : ℝ≥0) (x : Fin 6 → ℤ) : 0 ≤ markedKernel L b x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Facts at one earlier scale `b` of the mixture: the logarithm is controlled by the stopped one, the
correlation lengths compare as `ξ² v ≤ 2 ξ_b²`, and the marked kernel at `b` has the interpolated
scaled norms at the stopped scale. -/
theorem point_facts {L : ℕ} (hL : 1 ≤ L) {β b : ℝ≥0} {Cw A v : ℝ} (hA : 0 ≤ A)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβpos : 0 < (β : ℝ))
    (hd : 0 < flowLambda L β) (hdhalf : flowLambda L β ≤ 1 / 2)
    (hεw : Cw * flowLambda L β * Real.log (1 / flowLambda L β) ≤ 1 / 2)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbpos : 0 < (b : ℝ))
    (hv : 0 < v) (hχb : chiReal L b = v * chiReal L β)
    (hl : flowLambda L b ≤ 2 * flowLambda L β) (hlow : flowLambda L β ^ 2 ≤ flowLambda L b)
    (hxi : |xiSqReal L b / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L b))) - 1| ≤
      Cw * flowLambda L β * Real.log (1 / flowLambda L β))
    (hE : markedSquareIntegral L b ≤ A) :
    (0 ≤ Real.log (1 / flowLambda L b) ∧
      Real.log (1 / flowLambda L b) ≤ 2 * Real.log (1 / flowLambda L β)) ∧
    (∀ x, 0 ≤ markedKernel L b x) ∧ (∀ x, markedKernel L b x ≤ 1) ∧
    Summable (markedKernel L b) ∧ ∑' x, markedKernel L b x = 1 ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      scaledNorm L β (ENNReal.ofReal p) (markedKernel L b) ≤
        ENNReal.ofReal (3 * (1 + A) * v ^ (3 / p - 3)) := by
  have hLb : 0 < flowLambda L b := lt_of_lt_of_le (by positivity) hlow
  have hlog0 : 0 ≤ Real.log (1 / flowLambda L b) :=
    Real.log_nonneg ((le_div_iff₀ hLb).2 (by linarith))
  have hlog := Real.log_le_log (one_div_pos.mpr hLb)
    (one_div_le_one_div_of_le (sq_pos_of_pos hd) hlow)
  have hlog' : Real.log (1 / flowLambda L b) ≤ 2 * Real.log (1 / flowLambda L β) := by
    simpa [one_div, Real.log_inv, Real.log_pow] using hlog
  obtain ⟨hsum, h1⟩ := Auxiliary75.marked_mass hb
  have hq0 := markedKernel_nonneg L b
  have hq1 : ∀ x, markedKernel L b x ≤ 1 := fun x => by
    rw [← h1]; exact hsum.le_tsum x (fun y _ => hq0 y)
  refine ⟨⟨hlog0, hlog'⟩, hq0, hq1, hsum, h1, fun p hp1 hp2 => ?_⟩
  have hξb := Auxiliary92.corrLength_pos hL hbpos hb
  have hξβ := Auxiliary92.corrLength_pos hL hβpos hβ
  have hXb : 0 < xiSqReal L b := by
    by_contra h
    push Not at h
    have : corrLength L b = 0 := Real.sqrt_eq_zero'.2 h
    linarith
  have hXβ : 0 < xiSqReal L β := by
    by_contra h
    push Not at h
    have : corrLength L β = 0 := Real.sqrt_eq_zero'.2 h
    linarith
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  have hexp : Real.exp (-(flowTime L β - flowTime L b)) = v := by
    rw [flowTime, flowTime, hχb, Real.log_mul hv.ne' hχ.ne']
    rw [show -(Real.log (chiReal L β) - (Real.log v + Real.log (chiReal L β))) = Real.log v by
      ring, Real.exp_log hv]
  rw [hexp] at hxi
  have hlo := (abs_le.mp (hxi.trans hεw)).1
  have hratio : xiSqReal L β * v ≤ 2 * xiSqReal L b := by
    have hpos : 0 < xiSqReal L β * v := mul_pos hXβ hv
    have : 1 / 2 ≤ xiSqReal L b / (xiSqReal L β * v) := by linarith
    rw [le_div_iff₀ hpos] at this
    linarith
  have hxi2 : corrLength L β ^ 2 * v ≤ 2 * corrLength L b ^ 2 := by
    rw [corrLength, corrLength, Real.sq_sqrt hXβ.le, Real.sq_sqrt hXb.le]
    exact hratio
  have hpar := (Auxiliary426.parseval_marked hb).trans (ENNReal.ofReal_le_ofReal hE)
  exact q_scaled_le L (markedKernel L b) hq0 hsum h1 hA hv hp1 hp2 hξb hxi2 hpar

end Z6.Auxiliary2526
