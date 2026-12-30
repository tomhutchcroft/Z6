module

public import Mathlib
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import PercLib.Percolation.Bond.Intensity
import Z6.Proofs.EntryCalibratedScalarSlopesAux2

/-!
# Time and scale facts for the entry and exceptional rows

`χ` is injective below the critical intensity (so the stopped intensities of the target are those
of the inputs), the entry time grows with the range, and elementary real estimates for the
cross-scale comparison and the logarithmic factors.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2525

private theorem chi_strictMono {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (chiReal L) {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  have hdiag : ∀ x, Bridge.boxKernel L s(x, x) = 0 := by
    intro x
    simp [Bridge.boxKernel_mk, interaction]
  have hnonzero : Bridge.boxKernel L ≠ 0 := by
    intro hz
    have he := congrArg (fun k => k s((0 : Fin 6 → ℤ), Pi.single 0 1)) hz
    rw [Bridge.boxKernel_mk, sub_zero] at he
    exact (Real.toNNReal_pos.mpr (Foundations.interaction_single_pos hL)).ne' he
  have hder := (PercLib.Percolation.Bond.strictMonoOn_and_deriv_pos_toReal_chi_of_transitive
    (Bridge.boxKernel L) hdiag hnonzero (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ)).1
  have heq : chiReal L = fun b : ℝ => (PercLib.Percolation.Bond.chi
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0).toReal := by
    funext b
    rw [chiReal, Bridge.susceptibility_eq_chi]
  rw [heq]
  refine hder.mono fun b hb => ⟨hb.1, ?_⟩
  rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  exact hb.2

private theorem chiReal_zero (L : ℕ) : chiReal L ((0 : ℝ≥0) : ℝ) = 1 := by
  simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]

private theorem lt_chiReal_of_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : 1 < chiReal L b := by
  have hh : (0 : ℝ) < (b : ℝ) / 2 := by positivity
  have hcrit : ∀ c : ℝ, 0 ≤ c → c ≤ b → ENNReal.ofReal c < criticalIntensity L := by
    intro c hc hcb
    refine lt_of_le_of_lt ?_ hb
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hcb
  have h1 := one_le_chiReal (L := L) (hcrit _ hh.le (by linarith [b.coe_nonneg]))
  have h2 := chi_strictMono hL ⟨hh, hcrit _ hh.le (by linarith [b.coe_nonneg])⟩
    ⟨(by exact_mod_cast hb0 : (0 : ℝ) < b), hcrit _ b.coe_nonneg le_rfl⟩
    (by linarith [(by exact_mod_cast hb0 : (0 : ℝ) < b)])
  linarith

/-- `χ` is injective below the critical intensity. -/
theorem chiReal_inj {L : ℕ} (hL : 1 ≤ L) {b b' : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb' : (b' : ℝ≥0∞) < criticalIntensity L) (h : chiReal L b = chiReal L b') : b = b' := by
  have hcrit : ∀ c : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L →
      ENNReal.ofReal (c : ℝ) < criticalIntensity L := fun c hc => by
    rwa [ENNReal.ofReal_coe_nnreal]
  have key : ∀ c c' : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L →
      (c' : ℝ≥0∞) < criticalIntensity L → c < c' → chiReal L c < chiReal L c' := by
    intro c c' hc hc' hlt
    rcases (zero_le (a := c)).eq_or_lt with h0 | hpos
    · rw [← h0, chiReal_zero]
      exact lt_chiReal_of_pos hL (h0 ▸ hlt) hc'
    · exact chi_strictMono hL ⟨by exact_mod_cast hpos, hcrit c hc⟩
        ⟨by exact_mod_cast hpos.trans hlt, hcrit c' hc'⟩ (by exact_mod_cast hlt)
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · exact absurd h (key b b' hb hb' hlt).ne
  · exact heq
  · exact absurd h (key b' b hb' hb hgt).ne'

/-- The entry time eventually exceeds any bound. -/
theorem eventually_entryS0_ge (X : ℝ) : ∀ᶠ L : ℕ in atTop, X ≤ entryS0 L := by
  filter_upwards [Auxiliary603.tendsto_entryR.eventually_ge_atTop (max X 1)] with L hL
  rw [entryS0]
  have h1 : 1 ≤ entryR L := le_trans (le_max_right _ _) hL
  nlinarith [le_max_left X 1]

/-- `d log(1/d) ≤ 2 √d` on `(0, 1]`. -/
theorem mul_log_inv_le_sqrt {d : ℝ} (hd : 0 < d) :
    d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have hs : 0 < Real.sqrt (1 / d) := Real.sqrt_pos.mpr (by positivity)
  have hlog : Real.log (1 / d) = 2 * Real.log (Real.sqrt (1 / d)) := by
    rw [Real.log_sqrt (by positivity)]
    ring
  have hle : Real.log (Real.sqrt (1 / d)) ≤ Real.sqrt (1 / d) :=
    (Real.log_le_sub_one_of_pos hs).trans (by linarith)
  have hsq : d * Real.sqrt (1 / d) = Real.sqrt d := by
    rw [Real.sqrt_div' _ hd.le, Real.sqrt_one]
    have := Real.sq_sqrt hd.le
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    field_simp
    nlinarith
  rw [hlog]
  nlinarith [hle, hd]

/-- The relative-error comparison gives a positive lower bound. -/
theorem ratio_lower {xs D ε : ℝ} (hD : 0 ≤ D) (hε : ε ≤ 1 / 2)
    (hr : |xs / D - 1| ≤ ε) : 0 < D ∧ D / 2 ≤ xs := by
  have hD0 : 0 < D := by
    rcases hD.eq_or_lt with h | h
    · rw [← h, div_zero, zero_sub, abs_neg, abs_one] at hr
      linarith
    · exact h
  refine ⟨hD0, ?_⟩
  have h1 : 1 / 2 ≤ xs / D := by
    have := neg_abs_le (xs / D - 1)
    linarith
  rw [le_div_iff₀ hD0] at h1
  linarith

/-- The logarithmic factor of the late Fourier bound on `(0, 1]`. -/
theorem one_add_log_pow_le {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    1 + Real.log (1 / d) ^ 4 ≤ 2 * d ^ (-4 : ℝ) := by
  have hH0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hH : Real.log (1 / d) ≤ 1 / d :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hinv : d ^ (-4 : ℝ) = (1 / d) ^ 4 := by
    rw [Real.rpow_neg hd.le, one_div, inv_pow, ← Real.rpow_natCast]
    norm_num
  have h1 : 1 ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  have h4 : Real.log (1 / d) ^ 4 ≤ (1 / d) ^ 4 := pow_le_pow_left₀ hH0 hH 4
  have h5 : (1 : ℝ) ≤ (1 / d) ^ 4 := one_le_pow₀ h1
  rw [hinv]
  linarith

/-- A power of a monomial bound. -/
theorem rpow_le_monomial {x c d α p : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hd : 0 < d) (hp : 0 ≤ p)
    (h : x ≤ c * d ^ α) : x ^ p ≤ c ^ p * d ^ (α * p) := by
  calc x ^ p ≤ (c * d ^ α) ^ p := Real.rpow_le_rpow hx h hp
    _ = c ^ p * d ^ (α * p) := by
        rw [Real.mul_rpow hc (by positivity), ← Real.rpow_mul hd.le]

/-- A monomial with a large exponent is at most the one with exponent `5` on `(0, 1]`. -/
theorem monomial_le_five {c d α : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hd1 : d ≤ 1) (hα : 5 ≤ α) :
    c * d ^ α ≤ c * d ^ (5 : ℝ) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 hα) hc

/-- The final count of powers of `λ`. -/
theorem final_real {d CT Cφ CB Ke Φ2 a0 bh eh : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hCT : 0 ≤ CT)
    (hCφ : 0 ≤ Cφ) (hCB : 0 ≤ CB) (hKe : 0 ≤ Ke) (hΦ : Φ2 ≤ Cφ * d ^ (-2 : ℝ))
    (ha0 : 0 ≤ a0) (ha : a0 ≤ 2 * d ^ (48 : ℝ)) (hb0 : 0 ≤ bh) (hb : bh ≤ CB * d ^ (-1 : ℝ))
    (he0 : 0 ≤ eh) (he : eh ≤ Ke * d ^ (28 : ℝ)) :
    CT * Φ2 * (3 * (a0 ^ (1 / 2 : ℝ) * bh ^ (3 / 2 : ℝ)) + 2 * eh +
        3 * (eh ^ (1 / 2 : ℝ) * bh ^ (3 / 4 : ℝ))) ≤
      CT * Cφ * (3 * ((2 : ℝ) ^ (1 / 2 : ℝ) * CB ^ (3 / 2 : ℝ)) + 2 * Ke +
        3 * (Ke ^ (1 / 2 : ℝ) * CB ^ (3 / 4 : ℝ))) * d ^ 3 := by
  have h1 := rpow_le_monomial ha0 (by norm_num) hd (by norm_num : (0 : ℝ) ≤ 1 / 2) ha
  have h2 := rpow_le_monomial hb0 hCB hd (by norm_num : (0 : ℝ) ≤ 3 / 2) hb
  have h3 := rpow_le_monomial he0 hKe hd (by norm_num : (0 : ℝ) ≤ 1 / 2) he
  have h4 := rpow_le_monomial hb0 hCB hd (by norm_num : (0 : ℝ) ≤ 3 / 4) hb
  have t1 : a0 ^ (1 / 2 : ℝ) * bh ^ (3 / 2 : ℝ) ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * CB ^ (3 / 2 : ℝ) * d ^ (5 : ℝ) := by
    calc a0 ^ (1 / 2 : ℝ) * bh ^ (3 / 2 : ℝ)
        ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * d ^ ((48 : ℝ) * (1 / 2))) *
          (CB ^ (3 / 2 : ℝ) * d ^ ((-1 : ℝ) * (3 / 2))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * CB ^ (3 / 2 : ℝ) * d ^ ((45 / 2 : ℝ)) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hd]
          norm_num
      _ ≤ _ := monomial_le_five (by positivity) hd hd1 (by norm_num)
  have t2 : eh ≤ Ke * d ^ (5 : ℝ) := he.trans (monomial_le_five hKe hd hd1 (by norm_num))
  have t3 : eh ^ (1 / 2 : ℝ) * bh ^ (3 / 4 : ℝ) ≤
      Ke ^ (1 / 2 : ℝ) * CB ^ (3 / 4 : ℝ) * d ^ (5 : ℝ) := by
    calc eh ^ (1 / 2 : ℝ) * bh ^ (3 / 4 : ℝ)
        ≤ (Ke ^ (1 / 2 : ℝ) * d ^ ((28 : ℝ) * (1 / 2))) *
          (CB ^ (3 / 4 : ℝ) * d ^ ((-1 : ℝ) * (3 / 4))) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = Ke ^ (1 / 2 : ℝ) * CB ^ (3 / 4 : ℝ) * d ^ ((53 / 4 : ℝ)) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hd]
          norm_num
      _ ≤ _ := monomial_le_five (by positivity) hd hd1 (by norm_num)
  set S := 3 * ((2 : ℝ) ^ (1 / 2 : ℝ) * CB ^ (3 / 2 : ℝ)) + 2 * Ke +
    3 * (Ke ^ (1 / 2 : ℝ) * CB ^ (3 / 4 : ℝ))
  have hsum : 3 * (a0 ^ (1 / 2 : ℝ) * bh ^ (3 / 2 : ℝ)) + 2 * eh +
      3 * (eh ^ (1 / 2 : ℝ) * bh ^ (3 / 4 : ℝ)) ≤ S * d ^ (5 : ℝ) := by
    have : S * d ^ (5 : ℝ) = 3 * ((2 : ℝ) ^ (1 / 2 : ℝ) * CB ^ (3 / 2 : ℝ) * d ^ (5 : ℝ)) +
        2 * (Ke * d ^ (5 : ℝ)) + 3 * (Ke ^ (1 / 2 : ℝ) * CB ^ (3 / 4 : ℝ) * d ^ (5 : ℝ)) := by
      simp only [S]; ring
    rw [this]
    linarith
  have hS : 0 ≤ S := by positivity
  have hsum0 : 0 ≤ 3 * (a0 ^ (1 / 2 : ℝ) * bh ^ (3 / 2 : ℝ)) + 2 * eh +
      3 * (eh ^ (1 / 2 : ℝ) * bh ^ (3 / 4 : ℝ)) := by positivity
  calc CT * Φ2 * (3 * (a0 ^ (1 / 2 : ℝ) * bh ^ (3 / 2 : ℝ)) + 2 * eh +
        3 * (eh ^ (1 / 2 : ℝ) * bh ^ (3 / 4 : ℝ)))
      ≤ CT * (Cφ * d ^ (-2 : ℝ)) * (S * d ^ (5 : ℝ)) := by
        gcongr
    _ = CT * Cφ * S * (d ^ (-2 : ℝ) * d ^ (5 : ℝ)) := by ring
    _ = CT * Cφ * S * d ^ 3 := by
        rw [← Real.rpow_add hd]
        norm_num

/-- Moving the scale factors into the norms. -/
theorem scale_identity {ξ a b e : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (he : 0 ≤ e) :
    ξ ^ (3 : ℝ) * (3 * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * b) + 2 * e +
        3 * (e ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ))) =
      3 * (a ^ (1 / 2 : ℝ) * (ξ ^ (2 : ℝ) * b) ^ (3 / 2 : ℝ)) + 2 * (ξ ^ (3 : ℝ) * e) +
        3 * ((ξ ^ (3 : ℝ) * e) ^ (1 / 2 : ℝ) * (ξ ^ (2 : ℝ) * b) ^ (3 / 4 : ℝ)) := by
  have hb32 : b ^ (1 / 2 : ℝ) * b = b ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hb (by norm_num), Real.rpow_one]
  rw [Real.mul_rpow (by positivity) hb, Real.mul_rpow (by positivity) he,
    Real.mul_rpow (by positivity) hb, ← Real.rpow_mul hξ.le, ← Real.rpow_mul hξ.le,
    ← Real.rpow_mul hξ.le]
  have e1 : ξ ^ ((2 : ℝ) * (3 / 2)) = ξ ^ (3 : ℝ) := by norm_num
  have e2 : ξ ^ ((3 : ℝ) * (1 / 2)) * ξ ^ ((2 : ℝ) * (3 / 4)) = ξ ^ (3 : ℝ) := by
    rw [← Real.rpow_add hξ]; norm_num
  rw [e1, ← hb32]
  have : ξ ^ ((3 : ℝ) * (1 / 2)) * e ^ (1 / 2 : ℝ) * (ξ ^ ((2 : ℝ) * (3 / 4)) * b ^ (3 / 4 : ℝ)) =
      (ξ ^ ((3 : ℝ) * (1 / 2)) * ξ ^ ((2 : ℝ) * (3 / 4))) * (e ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ)) := by
    ring
  rw [this, e2]
  ring

theorem phi2_eq {C4 d : ℝ} (hC4 : 0 ≤ C4) (hd : 0 < d) :
    ((C4 * (2 * d ^ (-4 : ℝ))) ^ (1 / 4 : ℝ)) ^ 2 = (2 * C4) ^ (1 / 2 : ℝ) * d ^ (-2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  rw [show C4 * (2 * d ^ (-4 : ℝ)) = (2 * C4) * d ^ (-4 : ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd.le]
  norm_num

theorem bh_eq {CX d ξ : ℝ} (hξ : 0 < ξ) :
    ξ ^ (2 : ℝ) * ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / ξ ^ (2 : ℝ)) =
      (CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) := by
  have : 0 < ξ ^ (2 : ℝ) := by positivity
  field_simp

theorem bh_le {CX d : ℝ} (hCX : 0 ≤ CX) (hd : 0 < d) :
    (CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) ≤ CX ^ (1 / 3 : ℝ) * d ^ (-1 : ℝ) := by
  rw [Real.mul_rpow hCX (by positivity), ← Real.rpow_mul hd.le]
  norm_num

theorem eh_le {Cerr d ξ P : ℝ} (hC : 0 ≤ Cerr) (hd : 0 < d) (hd1 : d ≤ 1) (hξ : 0 < ξ)
    (hP : 100 ≤ P) :
    ξ ^ (3 : ℝ) * (2 * (Cerr * (2 * d) ^ P / (ξ ^ 2 * d ^ (48 : ℝ) / 2) ^ (3 / 2 : ℝ))) ≤
      2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ) * d ^ (28 : ℝ) := by
  have h1 : (ξ ^ 2 * d ^ (48 : ℝ) / 2) ^ (3 / 2 : ℝ) =
      ξ ^ (3 : ℝ) * d ^ (72 : ℝ) / 2 ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hξ.le, ← Real.rpow_mul hd.le]
    norm_num
  have h2 : (2 * d) ^ P = 2 ^ P * d ^ P := Real.mul_rpow (by norm_num) hd.le
  have h3 : d ^ P ≤ d ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hd1 hP
  have h4 : d ^ (100 : ℝ) = d ^ (72 : ℝ) * d ^ (28 : ℝ) := by
    rw [← Real.rpow_add hd]; norm_num
  rw [h1, h2]
  have hξ3 : 0 < ξ ^ (3 : ℝ) := by positivity
  have hd72 : 0 < d ^ (72 : ℝ) := by positivity
  have h23 : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have e : ξ ^ (3 : ℝ) * (2 * (Cerr * (2 ^ P * d ^ P) / (ξ ^ (3 : ℝ) * d ^ (72 : ℝ) /
      2 ^ (3 / 2 : ℝ)))) = 2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ) * (d ^ P / d ^ (72 : ℝ)) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hd72, mul_comm, ← h4]
  exact h3

end Auxiliary2525
end Z6
