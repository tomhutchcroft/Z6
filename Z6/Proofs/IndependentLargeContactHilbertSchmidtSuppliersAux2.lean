module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.Foundations.Rerooting
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.FlowVariables
public import Z6.Proofs.IndependentLargeContactHilbertSchmidtSuppliersAux
import Z6.Proofs.EntryLargeContactHilbertSchmidtFromCoarseHistoryAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Independent large contacts with the low-frequency part removed

The exceptional pairs (a cluster larger than `ζ λ^(-1/100)`) are controlled by the moments of the
normalized volume, and the good pairs by the high-frequency integral.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary2476

theorem volumeBiased_const_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ≥0∞) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => c * F A) = c * volumeBiased L β F := by
  simp only [Auxiliary214.volumeBiased_eq_tsum hβ]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  ring

/-- Exceptional clusters are controlled by a high moment of the normalized volume. -/
theorem bad_le {L : ℕ} {β : ℝ≥0} {d : ℝ} (hd0 : 0 < d) (A : Set (Fin 6 → ℤ))
    (h : ¬ normalizedVolume L β A ≤ d ^ (-(1 / 100) : ℝ)) :
    1 ≤ ENNReal.ofReal d * ENNReal.ofReal (normalizedVolume L β A) ^ 100 := by
  replace h := not_le.mp h
  have hu : (d ^ (-(1 / 100) : ℝ)) ^ 100 = d⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← Real.rpow_neg_one]
    norm_num
  have h2 : d⁻¹ < normalizedVolume L β A ^ 100 := by
    rw [← hu]
    exact pow_lt_pow_left₀ h (Real.rpow_pos_of_pos hd0 _).le (by norm_num)
  rw [← ENNReal.ofReal_pow (by
    have := h.trans_le' (Real.rpow_pos_of_pos hd0 (-(1 / 100) : ℝ)).le
    exact this.le), ← ENNReal.ofReal_mul hd0.le]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have : d * d⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
  nlinarith

/-- The constant of the independent large-contact bound. -/
noncomputable def Cfin (c Cm Ce Ct : ℝ) : ℝ :=
  4 * (2 * Ce ^ 2 * (2 ^ 6 / Real.pi ^ 6 * (1 - (2 : ℝ) ^ (-(9 / 5) : ℝ))⁻¹ +
      (Real.pi ^ 6)⁻¹) + Ct) / (continuumC4 * c ^ (7 / 2 : ℝ)) + 2 * Cm ^ 2 / c ^ 2

theorem continuumC4_pos : 0 < continuumC4 := by
  unfold continuumC4
  positivity

theorem frac_le {Q a G72 c72 d e C4 C1 x y : ℝ} (hQ : 0 ≤ Q) (ha : 0 < a) (hc : 0 < c72)
    (hd : 0 < d) (he : 0 < e) (hC4 : 0 < C4) (hC1 : 0 ≤ C1) (hx : 0 ≤ x)
    (hG : c72 * (d * e) ≤ G72) (hQe : Q * (a * G72) = 4 * d / C4)
    (hy : x ≤ y * a * e) :
    Q * (C1 * x) ≤ 4 * C1 / (C4 * c72) * y := by
  have hy0 : 0 ≤ y := by
    by_contra h
    push Not at h
    have : y * a * e < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h ha) he
    linarith
  have h1 : Q * a * (c72 * (d * e)) ≤ 4 * d / C4 := by
    calc Q * a * (c72 * (d * e)) ≤ Q * a * G72 :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = 4 * d / C4 := by rw [← hQe]; ring
  have h2 : Q * a * e ≤ 4 / (C4 * c72) := by
    have h3 : Q * a * e * (c72 * d) ≤ 4 / (C4 * c72) * (c72 * d) := by
      calc Q * a * e * (c72 * d) = Q * a * (c72 * (d * e)) := by ring
        _ ≤ 4 * d / C4 := h1
        _ = 4 / (C4 * c72) * (c72 * d) := by field_simp
    exact le_of_mul_le_mul_right h3 (by positivity)
  calc Q * (C1 * x) ≤ Q * (C1 * (y * a * e)) := by gcongr
    _ = C1 * y * (Q * a * e) := by ring
    _ ≤ C1 * y * (4 / (C4 * c72)) := by gcongr
    _ = _ := by ring

theorem Cfin_nonneg {c Cm Ce Ct : ℝ} (hc : 0 < c) (_hCm : 0 ≤ Cm) (_hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct) :
    0 ≤ Cfin c Cm Ce Ct := by
  unfold Cfin
  have hq2l : (2 : ℝ) ^ (-(9 / 5) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h0 : 0 ≤ 2 ^ 6 / Real.pi ^ 6 * (1 - (2 : ℝ) ^ (-(9 / 5) : ℝ))⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.2 hq2l.le))
  have := continuumC4_pos
  have hc72 : 0 < c ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
  positivity

theorem sqrt_mul_pow_three {G : ℝ} (hG : 0 < G) :
    Real.sqrt G * G ^ 3 = G ^ (7 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hG]
  norm_num

/-- The core estimate at one time, with the entry data abstracted as real parameters. -/
theorem core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {G χ d c Cm Ce Ct δ : ℝ} (hc : 0 < c) (hCm : 0 ≤ Cm) (hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct)
    (hδ : δ ≤ 1e-8) (hd0 : 0 < d) (hd1 : d ≤ 1) (hχ : 0 < χ) (hξ : 0 < corrLength L β)
    (hdef : d = continuumC4 * (zetaReal L β ^ 2 / (χ * corrLength L β ^ 6)))
    (hG : c * d ^ (2 / 7 + 8 * δ) ≤ G)
    (hcap : ∀ A B : Finset (Fin 6 → ℤ), (A.card : ℝ) ≤ zetaReal L β * d ^ (-(1 / 100) : ℝ) →
      (B.card : ℝ) ≤ zetaReal L β * d ^ (-(1 / 100) : ℝ) → ∀ x : Fin 6 → ℤ,
      (if Real.sqrt G * d ^ (1 / 40 : ℝ) * G * χ <
          (mergeRate L A (B.image (· + x))).toReal then
        (mergeRate L A (B.image (· + x))).toReal else 0) ≤
      4 * ‖(((mergeRate L A (B.image (· + x))).toReal : ℝ) : ℂ) -
        ∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L β ≤ d ^ (-(1 / 12) : ℝ)},
          (∑' z, (((mergeRate L A (B.image (· + z))).toReal : ℝ) : ℂ) * mFourier z θ) *
            conj (mFourier x θ)‖ ^ 2 / (Real.sqrt G * d ^ (1 / 40 : ℝ) * G * χ))
    (hm1 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (1 - 1)) ≤
      ENNReal.ofReal Cm)
    (hm101 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (101 - 1)) ≤
      ENNReal.ofReal Cm)
    (hq : ∀ θ : UnitAddTorus (Fin 6), (markedKernelHat L β θ).re ≤
      Ce * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + 1 / 10 : ℝ) +
        d ^ (min (3 / 5 : ℝ) 1 - 1 / 10)))
    (htail : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) |
        d ^ (-1 / 8 : ℝ) < torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β ≤
        ENNReal.ofReal (Ct * d ^ (14 / 100 : ℝ))) :
    volumeBiased L β (fun A => volumeBiased L β (fun B =>
      Hf L (Real.sqrt G * d ^ (1 / 40 : ℝ) * G * χ) G A B ^ 2)) ≤
      ENNReal.ofReal (Cfin c Cm Ce Ct * d ^ (1 / 10 : ℝ)) := by
  have hζ := Auxiliary214.zetaReal_pos' hβ
  have hθ' : d ^ (2 / 7 + 8 * (1e-8 : ℝ)) ≤ d ^ (2 / 7 + 8 * δ) :=
    Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by linarith)
  have hG' : c * d ^ (2 / 7 + 8 * (1e-8 : ℝ)) ≤ G :=
    (mul_le_mul_of_nonneg_left hθ' hc.le).trans hG
  have hdθ : 0 < d ^ (2 / 7 + 8 * (1e-8 : ℝ)) := Real.rpow_pos_of_pos hd0 _
  have hGpos : 0 < G := (mul_pos hc hdθ).trans_le hG'
  have ha : 0 < d ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hd0 _
  have ht0 : 0 < Real.sqrt G * d ^ (1 / 40 : ℝ) * G * χ :=
    mul_pos (mul_pos (mul_pos (Real.sqrt_pos.2 hGpos) ha) hGpos) hχ
  set t : ℝ := Real.sqrt G * d ^ (1 / 40 : ℝ) * G * χ with ht
  have hrc : Continuous fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm
    fun_prop
  have hS : MeasurableSet {θ : UnitAddTorus (Fin 6) |
      torusFreqNorm θ * corrLength L β ≤ d ^ (-(1 / 12) : ℝ)} :=
    (isClosed_le hrc continuous_const).measurableSet
  have hP : ∀ A : Finset (Fin 6 → ℤ),
      normalizedVolume L β (A : Set (Fin 6 → ℤ)) ≤ d ^ (-(1 / 100) : ℝ) ↔
        (A.card : ℝ) ≤ zetaReal L β * d ^ (-(1 / 100) : ℝ) := by
    intro A
    rw [normalizedVolume, Auxiliary214.encard_toReal_coe, div_le_iff₀ hζ, mul_comm]
  have hpt : ∀ A B : Finset (Fin 6 → ℤ),
      normalizedVolume L β (A : Set (Fin 6 → ℤ)) ≤ d ^ (-(1 / 100) : ℝ) →
      normalizedVolume L β (B : Set (Fin 6 → ℤ)) ≤ d ^ (-(1 / 100) : ℝ) →
      Hf L t G (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2 ≤
        ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G ^ 2)) *
          ∫⁻ θ in {θ : UnitAddTorus (Fin 6) |
            torusFreqNorm θ * corrLength L β ≤ d ^ (-(1 / 12) : ℝ)}ᶜ,
            Auxiliary589.mk L β (A : Set (Fin 6 → ℤ)) θ * Auxiliary589.mk L β (B : Set (Fin 6 → ℤ)) θ := by
    intro A B hA hB
    exact Hf_sq_out hL β ht0 hGpos hζ A B (fun y => (mergeRate L A (B.image (· + y))).toReal)
      (fun y => Auxiliary269.mergeRate_toReal_eq L A B y) hS
      (hcap A B ((hP A).1 hA) ((hP B).1 hB))
  have h1 := vb_vb_le (t := t) hL hβ hGpos
    (fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A ≤ d ^ (-(1 / 100) : ℝ))
    (fun A => ENNReal.ofReal d * ENNReal.ofReal (normalizedVolume L β A) ^ 100)
    (fun A hA => bad_le hd0 A hA)
    (ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G ^ 2))) hpt
  -- the exceptional part
  have hbad : volumeBiased L β (fun A => ENNReal.ofReal d *
      ENNReal.ofReal (normalizedVolume L β A) ^ 100) ≤ ENNReal.ofReal d * ENNReal.ofReal Cm := by
    rw [volumeBiased_const_mul hβ]
    gcongr
  have hone : volumeBiased L β (fun _ => (1 : ℝ≥0∞)) ≤ ENNReal.ofReal Cm := by
    simpa using hm1
  have hexc : ENNReal.ofReal (1 / G) ^ 2 *
      (volumeBiased L β (fun A => ENNReal.ofReal d *
        ENNReal.ofReal (normalizedVolume L β A) ^ 100) * volumeBiased L β (fun _ => 1) +
      volumeBiased L β (fun _ => 1) * volumeBiased L β (fun A => ENNReal.ofReal d *
        ENNReal.ofReal (normalizedVolume L β A) ^ 100)) ≤
      ENNReal.ofReal (2 * Cm ^ 2 / c ^ 2 * d ^ (1 / 10 : ℝ)) := by
    calc _ ≤ ENNReal.ofReal (1 / G) ^ 2 * (ENNReal.ofReal d * ENNReal.ofReal Cm *
          ENNReal.ofReal Cm + ENNReal.ofReal Cm * (ENNReal.ofReal d * ENNReal.ofReal Cm)) := by
          gcongr
      _ = ENNReal.ofReal ((1 / G) ^ 2 * (2 * (d * Cm ^ 2))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul hd0.le, ENNReal.ofReal_pow hCm, ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hu : 0 < (d ^ (2 / 7 + 8 * (1e-8 : ℝ))) ^ 2 := by positivity
          set u := (d ^ (2 / 7 + 8 * (1e-8 : ℝ))) ^ 2 with hudef
          have hdu : d ≤ d ^ (1 / 10 : ℝ) * u := by
            rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← Real.rpow_add hd0]
            calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
          have hG2 : c ^ 2 * u ≤ G ^ 2 := by
            rw [hudef, ← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hG' 2
          have hc2 : 0 < c ^ 2 * u := by positivity
          calc (1 / G) ^ 2 * (2 * (d * Cm ^ 2)) ≤ 1 / (c ^ 2 * u) * (2 * (d * Cm ^ 2)) := by
                rw [one_div_pow]
                gcongr
            _ ≤ 1 / (c ^ 2 * u) * (2 * (d ^ (1 / 10 : ℝ) * u * Cm ^ 2)) := by gcongr
            _ = 2 * Cm ^ 2 / c ^ 2 * d ^ (1 / 10 : ℝ) := by
                field_simp
  have hSc : {θ : UnitAddTorus (Fin 6) |
      torusFreqNorm θ * corrLength L β ≤ d ^ (-(1 / 12) : ℝ)}ᶜ =
      {θ : UnitAddTorus (Fin 6) | d ^ (-(1 / 12) : ℝ) < torusFreqNorm θ * corrLength L β} := by
    ext θ
    simp [not_le]
  have hRm : MeasurableSet {θ : UnitAddTorus (Fin 6) |
      d ^ (-(1 / 12) : ℝ) < torusFreqNorm θ * corrLength L β} :=
    (isOpen_lt continuous_const hrc).measurableSet
  have hint : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) |
        torusFreqNorm θ * corrLength L β ≤ d ^ (-(1 / 12) : ℝ)}ᶜ,
        ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 =
      ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) *
        ∫⁻ θ in {θ : UnitAddTorus (Fin 6) |
          d ^ (-(1 / 12) : ℝ) < torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 ∂nuMeasure L β := by
    rw [hSc]
    have := Auxiliary589.lintegral_volume_eq_nu hξ (Set.indicator {θ : UnitAddTorus (Fin 6) |
      d ^ (-(1 / 12) : ℝ) < torusFreqNorm θ * corrLength L β}
      (fun θ => ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2))
    rwa [lintegral_indicator hRm, lintegral_indicator hRm] at this
  have hfar := far_le hξ hd0 hd1 hCe hCt hq htail
  set C1 : ℝ := 2 * Ce ^ 2 * (2 ^ 6 / Real.pi ^ 6 * (1 - (2 : ℝ) ^ (-(9 / 5) : ℝ))⁻¹ +
    (Real.pi ^ 6)⁻¹) + Ct with hC1
  have hC1pos : 0 ≤ C1 := by
    have hq2l : (2 : ℝ) ^ (-(9 / 5) : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have : 0 ≤ 2 ^ 6 / Real.pi ^ 6 * (1 - (2 : ℝ) ^ (-(9 / 5) : ℝ))⁻¹ :=
      mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.2 hq2l.le))
    positivity
  -- the real estimate
  have hC4 := continuumC4_pos
  have hc72 : 0 < c ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
  have hG72 : c ^ (7 / 2 : ℝ) * (d * d ^ (28 * (1e-8 : ℝ))) ≤ G ^ (7 / 2 : ℝ) := by
    calc c ^ (7 / 2 : ℝ) * (d * d ^ (28 * (1e-8 : ℝ))) =
          (c * d ^ (2 / 7 + 8 * (1e-8 : ℝ))) ^ (7 / 2 : ℝ) := by
          rw [Real.mul_rpow hc.le hdθ.le, ← Real.rpow_mul hd0.le]
          congr 1
          rw [show d * d ^ (28 * (1e-8 : ℝ)) = d ^ (1 : ℝ) * d ^ (28 * (1e-8 : ℝ)) by
            rw [Real.rpow_one], ← Real.rpow_add hd0]
          norm_num
      _ ≤ G ^ (7 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hG' (by norm_num)
  have hzd : zetaReal L β ^ 2 / (χ * corrLength L β ^ 6) = d / continuumC4 := by
    rw [hdef]
    field_simp
  have hQe : 4 * zetaReal L β ^ 2 / (t * G ^ 2) * (corrLength L β ^ 6)⁻¹ *
      (d ^ (1 / 40 : ℝ) * G ^ (7 / 2 : ℝ)) = 4 * d / continuumC4 := by
    rw [← sqrt_mul_pow_three hGpos, ht]
    have : 4 * zetaReal L β ^ 2 / (Real.sqrt G * d ^ (1 / 40 : ℝ) * G * χ * G ^ 2) *
        (corrLength L β ^ 6)⁻¹ * (d ^ (1 / 40 : ℝ) * (Real.sqrt G * G ^ 3)) =
        4 * (zetaReal L β ^ 2 / (χ * corrLength L β ^ 6)) := by
      have hs := Real.sqrt_pos.2 hGpos
      field_simp
    rw [this, hzd]
    ring
  have hy : d ^ (14 / 100 : ℝ) ≤ d ^ (1 / 10 : ℝ) * d ^ (1 / 40 : ℝ) * d ^ (28 * (1e-8 : ℝ)) := by
    rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
  have hmain := frac_le (Q := 4 * zetaReal L β ^ 2 / (t * G ^ 2) * (corrLength L β ^ 6)⁻¹)
    (a := d ^ (1 / 40 : ℝ)) (G72 := G ^ (7 / 2 : ℝ)) (c72 := c ^ (7 / 2 : ℝ)) (d := d)
    (e := d ^ (28 * (1e-8 : ℝ))) (C4 := continuumC4) (C1 := C1) (x := d ^ (14 / 100 : ℝ))
    (y := d ^ (1 / 10 : ℝ)) (by positivity) ha hc72 hd0 (Real.rpow_pos_of_pos hd0 _) hC4
    hC1pos (Real.rpow_pos_of_pos hd0 _).le hG72 hQe hy
  have hK : ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G ^ 2)) *
      (∫⁻ θ in {θ : UnitAddTorus (Fin 6) |
        torusFreqNorm θ * corrLength L β ≤ d ^ (-(1 / 12) : ℝ)}ᶜ,
        ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2) ≤
      ENNReal.ofReal (4 * C1 / (continuumC4 * c ^ (7 / 2 : ℝ)) * d ^ (1 / 10 : ℝ)) := by
    rw [hint]
    calc _ ≤ ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G ^ 2)) *
          (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) * ENNReal.ofReal (C1 * d ^ (14 / 100 : ℝ))) := by
          gcongr
      _ = ENNReal.ofReal (4 * zetaReal L β ^ 2 / (t * G ^ 2) * (corrLength L β ^ 6)⁻¹ *
          (C1 * d ^ (14 / 100 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hmain
  refine h1.trans ?_
  refine (add_le_add hK hexc).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold Cfin
  rw [hC1]
  apply le_of_eq
  ring
