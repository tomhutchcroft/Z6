module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux
public import Z6.Proofs.DyadicSpatialRowRateOfInputsAux
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux2
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Bridge.Law

/-!
# The exceptional row

The exceptional row has the kernel `min(μ(y - x), e^C(x, y))`, where the error kernel `e^C` depends
on the cluster and is controlled only in `ℓ²`, uniformly. We interpolate `min(μ, e) ≤ μ^(1-θ) e^θ`,
apply Hölder in the summed site with exponents `2/θ` and `s = 2/(2-θ)`, and obtain a tested sum of
the translation-invariant test `h(v) = (∑_y μ(y)^((1-θ)s) g(v-y)^s)^(1/s)`. Its scaled norm is
bounded by the scaled Young inequality for the powers; all powers of `ξ` cancel against the `ℓ²`
normalization.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2630

/-- Hölder with exponents `2/θ` and `2/(2-θ)` on the lattice. -/
theorem holder_step (f G : (Fin 6 → ℤ) → ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∑' x, f x ^ θ * G x ≤
      (∑' x, f x ^ (2 : ℝ)) ^ (θ / 2) * (∑' x, G x ^ (2 / (2 - θ))) ^ ((2 - θ) / 2) := by
  have hpq : (2 / θ).HolderConjugate (2 / (2 - θ)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ h0]; linarith
    · rw [inv_div, inv_div]; ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure (Fin 6 → ℤ)) hpq
    (f := fun x => f x ^ θ) (g := G)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  simp only [lintegral_count, Pi.mul_apply] at h
  have e1 : ∀ x, (f x ^ θ) ^ (2 / θ) = f x ^ (2 : ℝ) := fun x => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  simp only [e1, one_div_div] at h
  exact h

/-- The restored exceptional row: a tested sum of the interpolated test. -/
theorem err_row_le (L : ℕ) (β : ℝ≥0)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (μ' : (Fin 6 → ℤ) → ℝ) (hμev : ∀ x, μ' (-x) = μ' x)
    (eT : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) {K : ℝ≥0∞}
    (hK : ∀ A a, (∑' y, ENNReal.ofReal (eT A a y) ^ (2 : ℝ)) ^ (θ / 2) ≤ K)
    (hρ : ∀ A x y, ρ A x y ≤
      ENNReal.ofReal (μ' (y - x)) ^ (1 - θ) * ENNReal.ofReal (eT A x y) ^ θ)
    (g : (Fin 6 → ℤ) → ℝ) (hE : (Fin 6 → ℤ) → ℝ≥0∞)
    (hEdef : ∀ v, hE v = (∑' y, ENNReal.ofReal (μ' y) ^ ((1 - θ) * (2 / (2 - θ))) *
      ENNReal.ofReal (g (v - y)) ^ (2 / (2 - θ))) ^ ((2 - θ) / 2))
    (hEfin : ∀ v, hE v ≠ ⊤) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    sourceRowRate L β ρ (fun x => ENNReal.ofReal (g x)) C w ≤
      ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 * K *
        testedSum (Auxiliary2102.convJ L (fun v => (hE v).toReal)) C w := by
  by_cases hC : C.Finite
  swap
  · simp [sourceRowRate, finLift, hC]
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 6 → ℤ), C = F := ⟨hC.toFinset, hC.coe_toFinset.symm⟩
  rw [sourceRowRate, finLift_coe, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  set s : ℝ := 2 / (2 - θ) with hs
  have hs0 : 0 < s := div_pos two_pos (by linarith)
  have hin : ∀ a, ∑' x, ρ F a x * ENNReal.ofReal (g (x - w)) ≤ K * hE (a - w) := by
    intro a
    calc ∑' x, ρ F a x * ENNReal.ofReal (g (x - w))
        ≤ ∑' x, ENNReal.ofReal (eT F a x) ^ θ *
            (ENNReal.ofReal (μ' (x - a)) ^ (1 - θ) * ENNReal.ofReal (g (x - w))) := by
          refine tsum_le_tsum fun x => ?_
          calc ρ F a x * ENNReal.ofReal (g (x - w))
              ≤ ENNReal.ofReal (μ' (x - a)) ^ (1 - θ) * ENNReal.ofReal (eT F a x) ^ θ *
                  ENNReal.ofReal (g (x - w)) := mul_le_mul' (hρ F a x) le_rfl
            _ = _ := by ring
      _ ≤ (∑' x, ENNReal.ofReal (eT F a x) ^ (2 : ℝ)) ^ (θ / 2) *
            (∑' x, (ENNReal.ofReal (μ' (x - a)) ^ (1 - θ) *
              ENNReal.ofReal (g (x - w))) ^ s) ^ ((2 - θ) / 2) :=
          holder_step _ _ h0 h1
      _ ≤ K * hE (a - w) := by
          refine mul_le_mul' (hK F a) (le_of_eq ?_)
          rw [hEdef]
          congr 1
          rw [← (Equiv.subLeft a).tsum_eq]
          refine tsum_congr fun y => ?_
          simp only [Equiv.subLeft_apply]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul,
            show a - y - a = -y by abel, hμev, show a - y - w = a - w - y by abel]
  have hout : ∀ v, ∑' a, ENNReal.ofReal (interaction L (a - v)) * hE (a - w) =
      Auxiliary2102.convJ L (fun v => (hE v).toReal) (v - w) := by
    intro v
    rw [Auxiliary2102.convJ_eq L _ (fun _ => ENNReal.toReal_nonneg), ENNReal.ofReal_tsum_of_nonneg
      (fun y => mul_nonneg (Bridge.interaction_nonneg L y) ENNReal.toReal_nonneg)
      (Auxiliary2102.summable_interaction_mul L _), ← (Equiv.subLeft v).tsum_eq]
    refine tsum_congr fun y => ?_
    simp only [Equiv.subLeft_apply]
    rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L y), ENNReal.ofReal_toReal (hEfin _),
      show v - y - v = -y by abel, Bridge.interaction_neg, show v - y - w = v - w - y by abel]
  calc ∑' a, ∑' x, ENNReal.ofReal (attachWeight L F a) * ρ F a x * ENNReal.ofReal (g (x - w))
      = ∑' a, ENNReal.ofReal (attachWeight L F a) *
          ∑' x, ρ F a x * ENNReal.ofReal (g (x - w)) := by
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by ring
    _ ≤ ∑' a, ENNReal.ofReal (attachWeight L F a) * (K * hE (a - w)) :=
        tsum_le_tsum fun a => mul_le_mul' le_rfl (hin a)
    _ = K * ∑ v ∈ F, ∑' a, ENNReal.ofReal (interaction L (a - v)) * hE (a - w) := by
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun a => ?_
        rw [attachWeight, ENNReal.ofReal_sum_of_nonneg
          (fun v _ => Bridge.interaction_nonneg L _), Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = K * testedSum (Auxiliary2102.convJ L (fun v => (hE v).toReal)) (F : Set (Fin 6 → ℤ)) w := by
        simp_rw [hout]
        rw [testedSum, Finset.tsum_subtype' F
          (fun v => Auxiliary2102.convJ L (fun v => (hE v).toReal) (v - w))]

/-- Scaled norms of powers: `‖f^t‖_(p) = ξ^(6(1-t)) ‖f‖_(tp)^t` for `f ≥ 0`. -/
theorem sn_pow (L : ℕ) (β : ℝ≥0) (hξ : 0 < corrLength L β) (f : (Fin 6 → ℤ) → ℝ)
    (hf : ∀ x, 0 ≤ f x) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    scaledNorm L β (ENNReal.ofReal p) (fun x => f x ^ t) =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - t))) *
        scaledNorm L β (ENNReal.ofReal (t * p)) f ^ t := by
  set ξ := corrLength L β with hξdef
  have htp : 0 < t * p := mul_pos ht hp
  have h1 := Auxiliary343.scaledNorm_rpow L β hp (fun x => f x ^ t)
  have h2 := Auxiliary343.scaledNorm_rpow L β htp f
  have e : ∀ x, ‖f x ^ t‖ₑ ^ p = ‖f x‖ₑ ^ (t * p) := fun x => by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf x) _), Real.eNorm_eq_ofReal (hf x),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf x) _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (hf x) htp.le, ← Real.rpow_mul (hf x)]
  simp only [e] at h1
  set S := ∫⁻ x, ‖f x‖ₑ ^ (t * p) ∂Measure.count
  have hX : scaledNorm L β (ENNReal.ofReal p) (fun x => f x ^ t) =
      (ENNReal.ofReal (ξ ^ (6 * (p - 1))) * S) ^ (1 / p) := by
    rw [← h1, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  have hY : scaledNorm L β (ENNReal.ofReal (t * p)) f ^ t =
      (ENNReal.ofReal (ξ ^ (6 * (t * p - 1))) * S) ^ (1 / p) := by
    rw [← h2, ← ENNReal.rpow_mul]
    congr 1; field_simp
  rw [hX, hY, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p), ← mul_assoc]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξ.le _) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξ.le _) (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hξ.le _), ← Real.rpow_mul hξ.le,
    ← Real.rpow_mul hξ.le, ← Real.rpow_add hξ]
  congr 2
  field_simp
  ring

/-- The scaled norm of the interpolated test `h = (μ^γ * g^s)^(1/s)`, `s = 2/(2-θ)`,
`γ = (1-θ)s`: `‖h‖_(r) ≤ ξ^(3θ) ‖μ‖_(pm)^(1-θ) ‖g‖_(pg)` under the Young relation. -/
theorem hE_norm (L : ℕ) (β : ℝ≥0) (hξ : 0 < corrLength L β) (μ' g : (Fin 6 → ℤ) → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ' x) (hg0 : ∀ x, 0 ≤ g x) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {r pm pg : ℝ} (hr : 0 < r) (hpm : 0 < pm) (hpg : 0 < pg)
    (hr1 : 1 ≤ (2 - θ) / 2 * r) (hpm1 : 1 ≤ pm / ((1 - θ) * (2 / (2 - θ))))
    (hpg1 : 1 ≤ pg / (2 / (2 - θ)))
    (hrel : 1 + ((2 - θ) / 2 * r)⁻¹ =
      (pm / ((1 - θ) * (2 / (2 - θ))))⁻¹ + (pg / (2 / (2 - θ)))⁻¹)
    (hE : (Fin 6 → ℤ) → ℝ≥0∞)
    (hEdef : ∀ v, hE v = (∑' y, ENNReal.ofReal (μ' y) ^ ((1 - θ) * (2 / (2 - θ))) *
      ENNReal.ofReal (g (v - y)) ^ (2 / (2 - θ))) ^ ((2 - θ) / 2)) :
    scaledNorm L β (ENNReal.ofReal r) (fun v => (hE v).toReal) ≤
      ENNReal.ofReal (corrLength L β ^ (3 * θ)) *
        scaledNorm L β (ENNReal.ofReal pm) μ' ^ (1 - θ) * scaledNorm L β (ENNReal.ofReal pg) g := by
  set ξ := corrLength L β with hξdef
  set s : ℝ := 2 / (2 - θ) with hs
  set γ : ℝ := (1 - θ) * s with hγ
  have hs0 : 0 < s := div_pos two_pos (by linarith)
  have hγ0 : 0 < γ := mul_pos (by linarith) hs0
  have hinv : (2 - θ) / 2 = 1 / s := by rw [hs]; field_simp
  set A : (Fin 6 → ℤ) → ℝ := fun y => μ' y ^ γ with hA
  set Bf : (Fin 6 → ℤ) → ℝ := fun u => g u ^ s with hBf
  set Hc : (Fin 6 → ℤ) → ℝ := fun v => ∑' y, A y * Bf (v - y) with hHc
  have hHc0 : ∀ v, 0 ≤ Hc v := fun v => tsum_nonneg fun y =>
    mul_nonneg (Real.rpow_nonneg (hμ0 y) _) (Real.rpow_nonneg (hg0 _) _)
  have hEt : (fun v => (hE v).toReal) = fun v => Hc v ^ (1 / s) := by
    funext v
    rw [hEdef, hinv, ← ENNReal.toReal_rpow, ENNReal.tsum_toReal_eq]
    · congr 1
      refine tsum_congr fun y => ?_
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (hμ0 y), ENNReal.toReal_ofReal (hg0 _)]
    · intro y
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hγ0.le ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top)
  rw [hEt]
  have hpow1 := sn_pow L β hξ Hc hHc0 (t := 1 / s) (p := r) (by positivity) hr
  have hrs : 1 / s * r = (2 - θ) / 2 * r := by rw [hinv]
  rw [hrs] at hpow1
  rw [hpow1]
  have hY := scaledNorm_convolution_le L β (p := ENNReal.ofReal (pm / γ))
    (q := ENNReal.ofReal (pg / s)) (r := ENNReal.ofReal ((2 - θ) / 2 * r))
    (ENNReal.one_le_ofReal.2 hpm1) (ENNReal.one_le_ofReal.2 hpg1)
    (ENNReal.one_le_ofReal.2 hr1)
    (young_ofReal (by positivity) (by positivity) (by positivity) hrel) A Bf
  have hA' := sn_pow L β hξ μ' hμ0 (t := γ) (p := pm / γ) hγ0 (by positivity)
  have hB' := sn_pow L β hξ g hg0 (t := s) (p := pg / s) hs0 (by positivity)
  have e1 : γ * (pm / γ) = pm := by field_simp
  have e2 : s * (pg / s) = pg := by field_simp
  rw [e1] at hA'
  rw [e2] at hB'
  set M := scaledNorm L β (ENNReal.ofReal pm) μ'
  set G := scaledNorm L β (ENNReal.ofReal pg) g
  have hstep : scaledNorm L β (ENNReal.ofReal ((2 - θ) / 2 * r)) Hc ≤
      ENNReal.ofReal (ξ ^ (6 * (1 - γ))) * M ^ γ * (ENNReal.ofReal (ξ ^ (6 * (1 - s))) * G ^ s) := by
    refine hY.trans (le_of_eq ?_)
    rw [← hA', ← hB']
  have hξp : ∀ a : ℝ, 0 ≤ ξ ^ a := fun a => Real.rpow_nonneg hξ.le a
  calc ENNReal.ofReal (ξ ^ (6 * (1 - 1 / s))) *
        scaledNorm L β (ENNReal.ofReal ((2 - θ) / 2 * r)) Hc ^ (1 / s)
      ≤ ENNReal.ofReal (ξ ^ (6 * (1 - 1 / s))) *
        (ENNReal.ofReal (ξ ^ (6 * (1 - γ))) * M ^ γ *
          (ENNReal.ofReal (ξ ^ (6 * (1 - s))) * G ^ s)) ^ (1 / s) := by
        gcongr
    _ = ENNReal.ofReal (ξ ^ (3 * θ)) * M ^ (1 - θ) * G := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul M, ← ENNReal.rpow_mul G,
          ENNReal.ofReal_rpow_of_nonneg (hξp _) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (hξp _) (by positivity),
          ← Real.rpow_mul hξ.le, ← Real.rpow_mul hξ.le]
        have eγ : γ * (1 / s) = 1 - θ := by rw [hγ]; field_simp
        have es : s * (1 / s) = 1 := by field_simp
        rw [eγ, es, ENNReal.rpow_one]
        have hx : ENNReal.ofReal (ξ ^ (6 * (1 - 1 / s))) *
            (ENNReal.ofReal (ξ ^ (6 * (1 - γ) * (1 / s))) *
              ENNReal.ofReal (ξ ^ (6 * (1 - s) * (1 / s)))) = ENNReal.ofReal (ξ ^ (3 * θ)) := by
          rw [← ENNReal.ofReal_mul (hξp _), ← ENNReal.ofReal_mul (hξp _), ← Real.rpow_add hξ,
            ← Real.rpow_add hξ]
          congr 2
          have h2θ : (2 - θ) ≠ 0 := (by linarith : (0 : ℝ) < 2 - θ).ne'
          rw [hγ, hs]
          field_simp
          ring
        rw [← hx]
        ring

/-- The interpolated test is finite when `μ ≤ 1` and `g` is bounded and summable. -/
theorem hE_fin (μ' g : (Fin 6 → ℤ) → ℝ) (hμ1 : ∀ x, μ' x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hgs : Summable g) {B : ℝ} (hgB : ∀ x, g x ≤ B) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) (v : Fin 6 → ℤ) :
    (∑' y, ENNReal.ofReal (μ' y) ^ ((1 - θ) * (2 / (2 - θ))) *
      ENNReal.ofReal (g (v - y)) ^ (2 / (2 - θ))) ^ ((2 - θ) / 2) ≠ ⊤ := by
  set s : ℝ := 2 / (2 - θ) with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ (by linarith)]; linarith
  have hB0 : 0 ≤ B := (hg0 0).trans (hgB 0)
  refine ENNReal.rpow_ne_top_of_nonneg (by linarith) ?_
  have hterm : ∀ y, ENNReal.ofReal (μ' y) ^ ((1 - θ) * s) * ENNReal.ofReal (g (v - y)) ^ s ≤
      ENNReal.ofReal (B ^ (s - 1) * g (v - y)) := by
    intro y
    have hμ : ENNReal.ofReal (μ' y) ^ ((1 - θ) * s) ≤ 1 :=
      ENNReal.rpow_le_one (by simpa using hμ1 y) (mul_nonneg (by linarith) (by linarith))
    calc ENNReal.ofReal (μ' y) ^ ((1 - θ) * s) * ENNReal.ofReal (g (v - y)) ^ s
        ≤ 1 * ENNReal.ofReal (g (v - y)) ^ s := mul_le_mul' hμ le_rfl
      _ = ENNReal.ofReal (g (v - y) ^ s) := by
          rw [one_mul, ENNReal.ofReal_rpow_of_nonneg (hg0 _) (by linarith)]
      _ ≤ ENNReal.ofReal (B ^ (s - 1) * g (v - y)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc g (v - y) ^ s = g (v - y) ^ (s - 1) * g (v - y) := by
                rw [← Real.rpow_add_one' (hg0 _) (by linarith)]; simp
            _ ≤ B ^ (s - 1) * g (v - y) := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (hg0 _) (hgB _) (by linarith)) (hg0 _)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (Real.rpow_nonneg hB0 _) (hg0 _))]
  · exact ENNReal.ofReal_ne_top
  · exact (hgs.comp_injective (Equiv.subLeft v).injective).mul_left _

/-- The `L^100` size of the exceptional row. -/
theorem err_size_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (μ' : (Fin 6 → ℤ) → ℝ) (hμ0 : ∀ x, 0 ≤ μ' x) (hμ1 : ∀ x, μ' x ≤ 1)
    (hμev : ∀ x, μ' (-x) = μ' x)
    (eT : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) {K : ℝ≥0∞} (hKfin : K ≠ ⊤)
    (hK : ∀ A a, (∑' y, ENNReal.ofReal (eT A a y) ^ (2 : ℝ)) ^ (θ / 2) ≤ K)
    (hρ : ∀ A x y, ρ A x y ≤
      ENNReal.ofReal (μ' (y - x)) ^ (1 - θ) * ENNReal.ofReal (eT A x y) ^ θ)
    (Φ : (Fin 6 → ℤ) → ℝ≥0∞) (g : (Fin 6 → ℤ) → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hgs : Summable g)
    {B : ℝ} (hgB : ∀ x, g x ≤ B) (hΦ : ∀ x, Φ x ≤ ENNReal.ofReal (g x))
    {CT : ℝ} (Fφ : ℝ≥0∞) {r pm pg : ℝ} (hr : 0 < r) (hpm : 0 < pm)
    (hpg : 0 < pg) (hr1 : 1 ≤ (2 - θ) / 2 * r) (hpm1 : 1 ≤ pm / ((1 - θ) * (2 / (2 - θ))))
    (hpg1 : 1 ≤ pg / (2 / (2 - θ)))
    (hrel : 1 + ((2 - θ) / 2 * r)⁻¹ =
      (pm / ((1 - θ) * (2 / (2 - θ))))⁻¹ + (pg / (2 / (2 - θ)))⁻¹)
    (htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) * Fφ *
          scaledNorm L β (ENNReal.ofReal r) (fun x => (g' x).toReal)) :
    (∫⁻ p, (sourceRowRate L β ρ Φ p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1 / 100 : ℝ) ≤
      ENNReal.ofReal CT * Fφ * K * (ENNReal.ofReal (corrLength L β ^ (3 * θ)) *
        scaledNorm L β (ENNReal.ofReal pm) μ' ^ (1 - θ) *
          scaledNorm L β (ENNReal.ofReal pg) g) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  set hE : (Fin 6 → ℤ) → ℝ≥0∞ := fun v => (∑' y, ENNReal.ofReal (μ' y) ^ ((1 - θ) * (2 / (2 - θ))) *
      ENNReal.ofReal (g (v - y)) ^ (2 / (2 - θ))) ^ ((2 - θ) / 2) with hEdef
  have hEfin : ∀ v, hE v ≠ ⊤ := hE_fin μ' g hμ1 hg0 hgs hgB h0 h1
  have hh0 : ∀ v, 0 ≤ (hE v).toReal := fun v => ENNReal.toReal_nonneg
  have hrow := err_row_le L β ρ μ' hμev eT h0 h1 hK hρ g hE (fun v => rfl) hEfin
  have hcval : ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 =
      ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) := by
    rw [← Auxiliary214.ofReal_chiReal hβ, ← ENNReal.ofReal_pow hχ.le,
      ENNReal.ofReal_div_of_pos (by positivity)]
  have hstep : (∫⁻ p, (sourceRowRate L β ρ Φ p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^
      (1 / ((100 : ℕ) : ℝ)) ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) * K *
      eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        testedSum (Auxiliary2102.convJ L (fun v => (hE v).toReal)) q.1 q.2)
        (ENNReal.ofReal ((100 : ℕ) : ℝ)) (rootedLaw L β) := by
    refine Auxiliary2102.lp_const_le (rootedLaw L β) 100 (by norm_num)
      (fun q => sourceRowRate L β ρ Φ q.1 q.2)
      (fun q => testedSum (Auxiliary2102.convJ L (fun v => (hE v).toReal)) q.1 q.2) _ ?_
      (fun q => ?_) (Auxiliary343.aestronglyMeasurable_rootedLaw L β _)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin
    · rw [← hcval]
      exact (row_mono L β ρ hΦ q.1 q.2).trans (hrow q.1 q.2)
  have e100 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [e100] at hstep
  refine hstep.trans ?_
  have hr1' : 1 ≤ r := by
    have : (2 - θ) / 2 * r ≤ r := by nlinarith
    linarith
  have htr := htree (Auxiliary2102.convJ L (fun v => (hE v).toReal)) (Auxiliary2102.convJ_lt_top L _ hh0)
  have hconv := Auxiliary2102.scaledNorm_convJ_le hL β (ENNReal.one_le_ofReal.2 hr1') _ hh0
  have hn := hE_norm L β hξ μ' g hμ0 hg0 h0 h1 hr hpm hpg hr1 hpm1 hpg1 hrel hE (fun v => rfl)
  have hξ6 : 0 < corrLength L β ^ 6 := pow_pos hξ 6
  calc ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) * K *
        eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
          testedSum (Auxiliary2102.convJ L (fun v => (hE v).toReal)) q.1 q.2)
          (ENNReal.ofReal 100) (rootedLaw L β)
      ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) * K *
        (ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) * Fφ *
          (ENNReal.ofReal (corrLength L β ^ (3 * θ)) *
            scaledNorm L β (ENNReal.ofReal pm) μ' ^ (1 - θ) *
              scaledNorm L β (ENNReal.ofReal pg) g)) := by
        gcongr
        exact htr.trans (by gcongr; exact hconv.trans hn)
    _ = _ := by
        have hc : ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
            ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) = ENNReal.ofReal CT := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [← hc]
        ring

end Auxiliary2630

end Z6
