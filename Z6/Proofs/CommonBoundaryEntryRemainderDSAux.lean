module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux

/-!
# Scaled-norm toolkit for the entry and exceptional arms

Generic estimates for the scaled lattice norms `‖f‖_(p) = ξ^(6(1-1/p)) ‖f‖_(ℓ^p)`: monotonicity
and the triangle inequality, scaled Hölder for `ξ⁶ f g`, the weak `3/2` norm under domination and
scaling, and the interpolation between the mass and the weak `3/2` norm for a kernel of arbitrary
mass.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

/-- The weak `3/2` norm is monotone under pointwise domination of absolute values. -/
theorem wn_mono (L : ℕ) (β : ℝ≥0) (p : ℝ) {f g : (Fin 6 → ℤ) → ℝ}
    (h : ∀ x, |f x| ≤ |g x|) : latticeWeakNorm L β p f ≤ latticeWeakNorm L β p g := by
  unfold latticeWeakNorm weakN
  refine iSup_mono fun E => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => ?_
  gcongr with x
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h x) (abs_nonneg _))

/-- The weak norm of a nonnegative multiple. -/
theorem wn_smul_le (L : ℕ) (β : ℝ≥0) (p : ℝ) {c : ℝ} (hc : 0 ≤ c) (f : (Fin 6 → ℤ) → ℝ) :
    latticeWeakNorm L β p (fun x => c * f x) ≤ ENNReal.ofReal c * latticeWeakNorm L β p f := by
  unfold latticeWeakNorm weakN
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun h0 => iSup_le fun h1 => ?_
  have e : ∀ x, ‖corrLength L β ^ 6 * (c * f x)‖ₑ =
      ENNReal.ofReal c * ‖corrLength L β ^ 6 * f x‖ₑ := by
    intro x
    rw [show corrLength L β ^ 6 * (c * f x) = c * (corrLength L β ^ 6 * f x) by ring,
      eNorm_mul, Real.eNorm_eq_ofReal hc]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  exact le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le h0 (le_iSup_of_le h1 le_rfl)))

/-- Scaled norms are monotone under pointwise domination of absolute values. -/
theorem sn_mono (L : ℕ) (β : ℝ≥0) (p : ℝ≥0∞) {f g : (Fin 6 → ℤ) → ℝ}
    (h : ∀ x, |f x| ≤ |g x|) : scaledNorm L β p f ≤ scaledNorm L β p g := by
  unfold scaledNorm
  refine mul_le_mul' le_rfl (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun x => ?_)
  simpa [Real.norm_eq_abs] using h x

/-- Scaled norms of nonnegative functions are monotone. -/
theorem sn_mono' (L : ℕ) (β : ℝ≥0) (p : ℝ≥0∞) {f g : (Fin 6 → ℤ) → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : scaledNorm L β p f ≤ scaledNorm L β p g :=
  sn_mono L β p fun x => by
    rw [abs_of_nonneg (h0 x), abs_of_nonneg ((h0 x).trans (h x))]
    exact h x

/-- The triangle inequality for the scaled norms. -/
theorem sn_add_le (L : ℕ) (β : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β p (fun x => f x + g x) ≤ scaledNorm L β p f + scaledNorm L β p g := by
  unfold scaledNorm
  rw [← mul_add]
  exact mul_le_mul' le_rfl (eLpNorm_add_le hp)

/-- Scaled norms of a nonnegative multiple. -/
theorem sn_const_mul (L : ℕ) (β : ℝ≥0) (p : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c)
    (g : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β p (fun x => c * g x) = ENNReal.ofReal c * scaledNorm L β p g := by
  have e : (fun x => c * g x) = c • g := rfl
  rw [scaledNorm, scaledNorm, e, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  ring

theorem toReal_inv_le_one' {p : ℝ≥0∞} (hp : 1 ≤ p) : p.toReal⁻¹ ≤ 1 := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  · have h1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hpt hp
      simpa using this
    exact inv_le_one_of_one_le₀ h1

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
  have h1 : 0 ≤ 6 * (1 - p.toReal⁻¹) := by linarith [toReal_inv_le_one' hp]
  have h2 : 0 ≤ 6 * (1 - s.toReal⁻¹) := by linarith [toReal_inv_le_one' hs]
  have hpow : ENNReal.ofReal (corrLength L β ^ (6 * (1 - r.toReal⁻¹))) *
      ENNReal.ofReal (corrLength L β ^ 6) =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
        ENNReal.ofReal (corrLength L β ^ (6 * (1 - s.toReal⁻¹))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hξ _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hξ _),
      ← Real.rpow_add_of_nonneg hξ h1 h2]
    have h6 : corrLength L β ^ 6 = corrLength L β ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h6]
    have hr0 : 0 ≤ 6 * (1 - r.toReal⁻¹) := by linarith [toReal_inv_le_one' hr]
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

/-- Young's exponent relation for positive real exponents. -/
theorem young_ofReal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 1 + c⁻¹ = a⁻¹ + b⁻¹) :
    1 + (ENNReal.ofReal c)⁻¹ = (ENNReal.ofReal a)⁻¹ + (ENNReal.ofReal b)⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (inv_pos.2 ha).le (inv_pos.2 hb).le,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (inv_pos.2 hc).le, h]

noncomputable def weakConst (r : ℝ) : ℝ := (r * (1 / (r - 1) + 1 / (3 / 2 - r))) ^ (1 / r)

theorem weakConst_nonneg {r : ℝ} (h1 : 1 < r) (h2 : r < 3 / 2) : 0 ≤ weakConst r := by
  have : 0 < 3 / 2 - r := by linarith
  have : 0 < r - 1 := by linarith
  unfold weakConst
  exact Real.rpow_nonneg (by positivity) _

/-- Interpolation between the mass `M` and the weak `3/2` norm:
`‖f‖_(r) ≤ C_r M^(3/r-2) N_(3/2)(f)^(3-3/r)` for `1 < r < 3/2`. -/
theorem scaled_weak {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (f : (Fin 6 → ℤ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hs : Summable f) {M : ℝ} (hM : 0 < M)
    (hmass : ∑' x, f x ≤ M) {r : ℝ} (h1 : 1 < r) (h2 : r < 3 / 2) :
    scaledNorm L β (ENNReal.ofReal r) f ≤
      ENNReal.ofReal (weakConst r * M ^ (3 / r - 2)) *
        latticeWeakNorm L β (3 / 2) f ^ (3 - 3 / r) := by
  have hr0 : 0 < r := by linarith
  have he : 0 < 3 - 3 / r := by
    have : 3 / r < 3 := by rw [div_lt_iff₀ hr0]; linarith
    linarith
  set F : (Fin 6 → ℤ) → ℝ := fun x => M⁻¹ * f x with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (inv_nonneg.2 hM.le) (hf0 x)
  have hFs : Summable F := hs.mul_left _
  have hFm : ∑' x, F x ≤ 1 := by
    rw [hF, tsum_mul_left, inv_mul_le_iff₀ hM, mul_one]
    exact hmass
  have hw := Auxiliary336.scaledNorm_le_weak hξ F hF0 hFs hFm h1 h2
  have hfF : f = fun x => M * F x := by
    funext x; rw [hF]; field_simp
  have hN : latticeWeakNorm L β (3 / 2) F ≤
      ENNReal.ofReal M⁻¹ * latticeWeakNorm L β (3 / 2) f :=
    wn_smul_le L β (3 / 2) (inv_nonneg.2 hM.le) f
  have e3 : 3 * (1 - 1 / r) = 3 - 3 / r := by ring
  rw [e3] at hw
  calc scaledNorm L β (ENNReal.ofReal r) f
      = ENNReal.ofReal M * scaledNorm L β (ENNReal.ofReal r) F := by
        rw [hfF, sn_const_mul L β _ hM.le]
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (weakConst r) *
          latticeWeakNorm L β (3 / 2) F ^ (3 - 3 / r)) := by
        gcongr
        exact hw
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (weakConst r) *
          (ENNReal.ofReal M⁻¹ * latticeWeakNorm L β (3 / 2) f) ^ (3 - 3 / r)) := by
        gcongr
    _ = ENNReal.ofReal (weakConst r * M ^ (3 / r - 2)) *
          latticeWeakNorm L β (3 / 2) f ^ (3 - 3 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ he.le, ENNReal.ofReal_rpow_of_nonneg
          (inv_nonneg.2 hM.le) he.le]
        have hk : M * (M⁻¹ ^ (3 - 3 / r)) = M ^ (3 / r - 2) := by
          rw [Real.inv_rpow hM.le, ← Real.rpow_neg hM.le]
          nth_rewrite 1 [← Real.rpow_one M]
          rw [← Real.rpow_add hM]
          congr 1; ring
        rw [ENNReal.ofReal_mul (weakConst_nonneg h1 h2), ← hk,
          ENNReal.ofReal_mul hM.le]
        ring

end Auxiliary2568

end Z6
