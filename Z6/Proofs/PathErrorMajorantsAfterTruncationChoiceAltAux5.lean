module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding

/-!
# Choice of powers and estimates for the common path scale

The pivotal tail power may depend on the fixed path length.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977.PathErrorMajorantsAfterTruncationChoice

noncomputable section

abbrev ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
abbrev alpha (n : ℕ) := ca / (8 * n)
abbrev gamma := ca / 4
abbrev expo (n : ℕ) := -((n - 1 : ℕ) : ℝ) * alpha n

theorem alpha_pos (n : ℕ) [NeZero n] : 0 < alpha n := by
  unfold alpha ca
  have := NeZero.pos n
  positivity

theorem gain (n : ℕ) [NeZero n] :
    1 + ca / 2 ≤ 1 + ca - ((n - 1 : ℕ) : ℝ) * alpha n - gamma := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have he : (n : ℝ) * alpha n = ca / 8 := by
    unfold alpha
    field_simp
  have h := mul_le_mul_of_nonneg_right
    (show ((n - 1 : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1) (alpha_pos n).le
  rw [he] at h
  unfold gamma
  linarith [show 0 < ca by norm_num [ca]]

abbrev scale (H : ℝ) := 4 * H * H
abbrev price (H l c : ℝ) := ENNReal.ofReal (scale H * l ^ (1 + c))
abbrev charge (H l c B : ℝ) := price H l c * ENNReal.ofReal B

structure Rates (n s : ℕ) (H l c G : ℝ) : Prop where
  large : 2 ≤ H
  pos : 0 < l
  small : l ≤ 1
  exponent : c ≤ ca / 2
  power : 3 ≤ (s : ℝ) * alpha n
  lower : l ^ (0.287 : ℝ) ≤ H * G

namespace Rates

variable {n s : ℕ} {H l c G a B p : ℝ} (r : Rates n s H l c G)
include r

theorem Hpos : 0 < H := lt_of_lt_of_le (by norm_num) r.large

theorem Hscale : H ≤ scale H := by
  unfold scale
  nlinarith [r.large]

theorem c_le : c ≤ 1 := r.exponent.trans (by norm_num [ca])

theorem pow_le (hp : 1 + c ≤ p) : l ^ p ≤ l ^ (1+c) :=
  Real.rpow_le_rpow_of_exponent_ge r.pos r.small hp

theorem price_le (ha : a ≤ H) (hp : 1 + c ≤ p) :
    ENNReal.ofReal (a * l ^ p) ≤ price H l c :=
  ENNReal.ofReal_le_ofReal (mul_le_mul (ha.trans r.Hscale) (r.pow_le hp)
    (Real.rpow_nonneg r.pos.le _) (r.Hpos.le.trans r.Hscale))

theorem inverse_le (ha : a ≤ H) (hp : 3 ≤ p) :
    ENNReal.ofReal (a * G⁻¹ * l ^ p) ≤ price H l c := by
  have hl := r.pos
  have hh := r.Hpos
  have hg : 0 < G := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos hl _).trans_le r.lower) hh.le
  have hi : G⁻¹ ≤ H * l ^ (-0.287 : ℝ) := by
    rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hg,
      div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hl _), one_mul]
    exact r.lower
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ H * (H * l ^ (-0.287 : ℝ)) * l ^ p := by gcongr
    _ = H * H * l ^ (-0.287 + p) := by rw [Real.rpow_add hl]; ring
    _ ≤ scale H * l ^ (1 + c) := mul_le_mul
      (by unfold scale; nlinarith [sq_nonneg H]) (r.pow_le (by linarith [r.c_le]))
      (by positivity) (by unfold scale; positivity)

theorem pair_le [NeZero n] {P e : ℝ} {d : ℝ≥0∞} (ha : a ≤ H) (hP : P ≤ H)
    (he : expo n - gamma ≤ e)
    (hd : d ≤ 4 * ENNReal.ofReal (P * l ^ (1 + ca))) :
    ENNReal.ofReal a * ENNReal.ofReal (l ^ e) * d ≤ price H l c := by
  have hh := r.Hpos
  have hl := r.pos
  have h₁ : 1 + c ≤ e + (1 + ca) := by
    unfold expo at he
    rw [neg_mul] at he
    calc
      1 + c ≤ 1 + ca / 2 := by gcongr; exact r.exponent
      _ ≤ _ := (gain n).trans (by
        convert add_le_add_left he (1 + ca) using 1
        ring)
  calc
    _ ≤ ENNReal.ofReal H * ENNReal.ofReal (l ^ e) *
        (4 * ENNReal.ofReal (H * l ^ (1 + ca))) := by
          apply mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _)
          exact hd.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hP (by positivity))) _)
    _ = ENNReal.ofReal (scale H * l ^ (e + (1 + ca))) := by
      rw [Real.rpow_add hl e (1 + ca), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul hh.le, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold scale
      ac_rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (r.pow_le h₁) (by unfold scale; positivity))

theorem cap_le [NeZero n] {P : ℝ} {x d : ℝ≥0∞} (ha : a ≤ H) (hP : P ≤ H)
    (hB : 0 < B)
    (hx : x / ENNReal.ofReal B ≤ ENNReal.ofReal a * ENNReal.ofReal (l ^ expo n) * d)
    (hd : d ≤ 4 * ENNReal.ofReal (P * l ^ (1 + ca))) :
    x ≤ charge H l c B :=
  (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top).mp
    (hx.trans (r.pair_le ha hP (sub_le_self _ (by norm_num [gamma, ca])) hd))

theorem big_cap_le [NeZero n] {P : ℝ} {x d : ℝ≥0∞} (ha : a ≤ H) (hP : P ≤ H)
    (hB : 0 < B)
    (hx : x ≤ ENNReal.ofReal (a * B * l ^ (expo n - gamma)) * d)
    (hd : d ≤ 4 * ENNReal.ofReal (P * l ^ (1 + ca))) :
    x ≤ charge H l c B := by
  refine hx.trans ?_
  rw [show a * B * l ^ (expo n - gamma) = B * (l ^ (expo n - gamma) * a) by ring,
    ENNReal.ofReal_mul hB.le, ENNReal.ofReal_mul (Real.rpow_nonneg r.pos.le _),
    mul_comm (ENNReal.ofReal (l ^ _)), mul_assoc, mul_comm]
  exact mul_le_mul_left (r.pair_le ha hP le_rfl hd) _

theorem tail_le (ha : a ≤ H) (hp : 3 ≤ p) (hB : 0 < B) :
    ENNReal.ofReal (a * B * G⁻¹ * l ^ p) ≤ charge H l c B := by
  rw [show a * B * G⁻¹ * l ^ p = B * (a * G⁻¹ * l ^ p) by ring,
    ENNReal.ofReal_mul hB.le, mul_comm]
  exact mul_le_mul_left (r.inverse_le ha hp) _

theorem plain_le (ha : a ≤ H) (hp : 1 + c ≤ p) (hB : 0 < B) :
    ENNReal.ofReal (a * B * l ^ p) ≤ charge H l c B := by
  rw [show a * B * l ^ p = B * (a * l ^ p) by ring, ENNReal.ofReal_mul hB.le, mul_comm]
  exact mul_le_mul_left (r.price_le ha hp) _

end Rates

theorem rates_of_lower {n s : ℕ} {H l c G g : ℝ}
    (hH : 2 ≤ H) (hl : 0 < l) (hl' : l ≤ 1) (hc : c ≤ ca / 2)
    (hs : 3 ≤ (s : ℝ) * alpha n) (hg : 0 < g) (hgi : g⁻¹ ≤ H)
    (hG : g * l ^ (0.287 : ℝ) ≤ G) : Rates n s H l c G := by
  refine ⟨hH,hl,hl',hc,hs,?_⟩
  calc
    _ = g⁻¹ * (g * l ^ (0.287 : ℝ)) := (inv_mul_cancel_left₀ hg.ne' _).symm
    _ ≤ _ := mul_le_mul hgi hG (by positivity) (by linarith)

theorem unscale {H l c B x : ℝ} {a : ℝ≥0∞}
    (hH : 0 < H) (hl : 0 < l) (hB : 0 < B) (hx : 0 ≤ x)
    (ha : a ≤ ENNReal.ofReal x * charge H l c B) :
    a / ENNReal.ofReal (l * B) ≤ ENNReal.ofReal (x * scale H * l ^ c) := by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (mul_pos hl hB)).ne' ENNReal.ofReal_ne_top]
  refine ha.trans_eq ?_
  have hscale : 0 < scale H := by unfold scale; positivity
  unfold charge price
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hx,
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_add hl, Real.rpow_one]
  congr 1
  ring

theorem unit_eq (n L : ℕ) (β : ℝ≥0) :
    flowG L β * chiReal L β * cycleUnitU L β (n + 1) =
      flowLambda L β * (flowG L β ^ (n+2) * chiReal L β ^ (n+3)) := by
  simp only [cycleUnitU, pow_succ, mul_pow]
  ring

theorem exponent_le (n : ℕ) [NeZero n] {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) :
    l ^ (1 + ca - ((n - 1 : ℕ) : ℝ) * alpha n - gamma) ≤ l ^ (1 + ca / 2) :=
  Real.rpow_le_rpow_of_exponent_ge hl hl' (gain n)

end
end Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
end Z6
